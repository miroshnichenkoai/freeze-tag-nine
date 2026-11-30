import FreezeTag.Circle
import FreezeTag.Schedule
import FreezeTag.ArcSem

/-!
# From the unit circle to arc data: configurations, the two sides of a point, served sides

A configuration of `n` points: a parametrization `e` and angles `θ 0 < θ 1 < ...` with `θ (k + n) = θ k + 2π`;
the points are `circlePt e (θ k)`, `k < n`, and the gap `k` is the arc from point `k` to point `k + 1`. The
labels can be rotated so that gap 0 is a largest gap.

One side of a point is described by its angle `φ0` and the angles `φ 1 < ... < φ (n - 1)` of the other points in
`(φ0, φ0 + 2π)`; the counterclockwise side of point `i` uses `e` and `φ s = θ (i + s)`, the clockwise side uses the
reflected parametrization `e.trans conjL` (angles negated). `sideA` lists the points at offset at most `Λ`,
`sideC` the window: offset in `(Λ, L]` (closed) or `(Λ, L)` (open). `sideServed_of_not_bad` is Lemmas W2a and
W3a: a side that is not `BadSide` is served in the sense of Lemma W4.
-/

open Real Set

set_option linter.unusedSectionVars false

noncomputable section

namespace FreezeTag

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Complex conjugation as a real linear equivalence. -/
def conjL : ℂ ≃ₗ[ℝ] ℂ := Complex.conjLIE.toLinearEquiv

theorem circlePt_conj (e : V ≃ₗ[ℝ] ℂ) (t : ℝ) : circlePt (e.trans conjL) t = circlePt e (-t) := by
  have h : (e.trans conjL).symm (Complex.exp (t * Complex.I)) =
      e.symm (Complex.exp ((-t : ℝ) * Complex.I)) := by
    rw [LinearEquiv.symm_trans_apply]
    congr 1
    have h1 : conjL.symm (Complex.exp (t * Complex.I)) = (starRingEnd ℂ) (Complex.exp (t * Complex.I)) := by
      simp [conjL]
    rw [h1, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]
  unfold circlePt
  rw [h]

theorem arcLen_conj (e : V ≃ₗ[ℝ] ℂ) {a b : ℝ} (hab : a ≤ b) :
    arcLen (e.trans conjL) a b = arcLen e (-b) (-a) := by
  unfold arcLen
  have hf : circlePt (e.trans conjL) = circlePt e ∘ Neg.neg := funext (circlePt_conj e)
  rw [hf, eVariationOn.comp_eq_of_antitoneOn (circlePt e) Neg.neg (fun x _ y _ h => neg_le_neg h),
    image_neg_Icc]

theorem perimeter_conj (e : V ≃ₗ[ℝ] ℂ) : perimeter (e.trans conjL) = perimeter e := by
  have h1 : perimeter (e.trans conjL) = arcLen (e.trans conjL) 0 (2 * π) := rfl
  rw [h1, arcLen_conj e (by positivity), ← arcLen_full e (-(2 * π))]
  congr 1
  ring

open Classical in
/-- The points of a side at offset at most `Λ`, in order. -/
def sideA (e : V ≃ₗ[ℝ] ℂ) (φ0 : ℝ) (φ : ℕ → ℝ) (n : ℕ) : List V :=
  (((List.range (n - 1)).map (· + 1)).filter (fun s => decide (arcLen e φ0 (φ s) ≤ bigLambda V))).map
    (fun s => circlePt e (φ s))

open Classical in
/-- The window of a side, in order: offset in `(Λ, L]` if `closed`, else in `(Λ, L)`. -/
def sideC (e : V ≃ₗ[ℝ] ℂ) (φ0 : ℝ) (φ : ℕ → ℝ) (n : ℕ) (closed : Bool) : List V :=
  (((List.range (n - 1)).map (· + 1)).filter (fun s => decide (bigLambda V < arcLen e φ0 (φ s) ∧
    (if closed then arcLen e φ0 (φ s) ≤ perimeter e / 2 else arcLen e φ0 (φ s) < perimeter e / 2)))).map
    (fun s => circlePt e (φ s))

/-! ## Lists and walks along a side -/

/-- The indices `1, ..., m` of a side. -/
theorem map_succ_range_eq (m : ℕ) : (List.range m).map (· + 1) = List.range' 1 m := by
  rw [List.range'_eq_map_range]
  congr 1
  funext x
  omega

/-- A filter that is false, then true, then false along consecutive integers. -/
theorem filter_range'_eq (P : ℕ → Bool) (c x y z : ℕ)
    (hx : ∀ s, c ≤ s → s < c + x → P s = false)
    (hy : ∀ s, c + x ≤ s → s < c + x + y → P s = true)
    (hz : ∀ s, c + x + y ≤ s → s < c + x + y + z → P s = false) :
    (List.range' c (x + y + z)).filter P = List.range' (c + x) y := by
  have h1 : (List.range' c x).filter P = [] := List.filter_eq_nil_iff.mpr fun s hs => by
    rw [List.mem_range'_1] at hs; simp [hx s hs.1 hs.2]
  have h2 : (List.range' (c + x) y).filter P = List.range' (c + x) y :=
    List.filter_eq_self.mpr fun s hs => by
      rw [List.mem_range'_1] at hs; exact hy s hs.1 (by omega)
  have h3 : (List.range' (c + x + y) z).filter P = [] := List.filter_eq_nil_iff.mpr fun s hs => by
    rw [List.mem_range'_1] at hs; simp [hz s hs.1 hs.2]
  have a1 : List.range' c x ++ List.range' (c + x) y = List.range' c (x + y) := by
    simp
  have a2 : List.range' c (x + y) ++ List.range' (c + x + y) z = List.range' c (x + y + z) := by
    simp [Nat.add_assoc]
  rw [← a2, ← a1, List.filter_append, List.filter_append, h1, h2, h3]
  simp

/-- Fact M for a walk forward along consecutive points of a side. -/
theorem walkLen_range'_le (e : V ≃ₗ[ℝ] ℂ) (φ : ℕ → ℝ) (β : ℝ) :
    ∀ (m c : ℕ) (α : ℝ), α ≤ β → (∀ s, c ≤ s → s < c + m → α ≤ φ s ∧ φ s ≤ β) →
      (∀ s t, c ≤ s → s ≤ t → t < c + m → φ s ≤ φ t) →
      walkLen (circlePt e α) ((List.range' c m).map (fun s => circlePt e (φ s))) ≤ arcLen e α β
  | 0, c, α, hαβ, _, _ => by simp [walkLen, arcLen_nonneg]
  | m + 1, c, α, hαβ, hb, hm => by
    rw [List.range'_succ, List.map_cons, walkLen]
    have h1 := hb c le_rfl (by omega)
    have ih := walkLen_range'_le e φ β m (c + 1) (φ c) h1.2
      (fun s hs1 hs2 => ⟨hm c s le_rfl (by omega) (by omega), (hb s (by omega) (by omega)).2⟩)
      (fun s t hs1 hs2 hs3 => hm s t (by omega) hs2 (by omega))
    calc _ ≤ arcLen e α (φ c) + arcLen e (φ c) β := add_le_add (dist_le_arcLen e h1.1) ih
      _ = arcLen e α β := arcLen_add e h1.1 h1.2

/-- Fact M for a walk backward along consecutive points of a side. -/
theorem walkLen_reverse_range'_le (e : V ≃ₗ[ℝ] ℂ) (φ : ℕ → ℝ) (c : ℕ) :
    ∀ j : ℕ, (∀ s t, c ≤ s → s ≤ t → t ≤ c + j → φ s ≤ φ t) →
      walkLen (circlePt e (φ (c + j))) ((List.range' c j).map (fun s => circlePt e (φ s))).reverse ≤
        arcLen e (φ c) (φ (c + j))
  | 0, _ => by simp [walkLen, arcLen_nonneg]
  | j + 1, hm => by
    have ih := walkLen_reverse_range'_le e φ c j (fun s t h1 h2 h3 => hm s t h1 h2 (by omega))
    rw [List.range'_concat, List.map_append, List.reverse_append]
    simp only [one_mul, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, walkLen]
    have h1 : φ c ≤ φ (c + j) := hm c (c + j) le_rfl (by omega) (by omega)
    have h2 : φ (c + j) ≤ φ (c + (j + 1)) := hm _ _ (by omega) (by omega) le_rfl
    rw [norm_sub_rev, ← arcLen_add e h1 h2, add_comm (arcLen e (φ c) (φ (c + j)))]
    exact add_le_add (dist_le_arcLen e h2) ih

/-- The server part of a side: from `z` at time `t0`, go to the point `k` of the window `lo..b`, then walk
back to `lo` and forward to `b`. -/
theorem served_split (e : V ≃ₗ[ℝ] ℂ) (φ : ℕ → ℝ) {lo k b : ℕ} (hlk : lo ≤ k) (hkb : k ≤ b)
    (hm : ∀ s t, lo ≤ s → s ≤ t → t ≤ b → φ s ≤ φ t) (z : V) (hz : ‖z‖ = 1) (t0 lam : ℝ)
    (h : t0 + 2 + max (arcLen e (φ lo) (φ k)) (arcLen e (φ k) (φ b)) ≤ lam) :
    ∃ (B : List V) (xk : V) (F : List V),
      (List.range' lo (b + 1 - lo)).map (fun s => circlePt e (φ s)) = B ++ xk :: F ∧
      t0 + ‖xk - z‖ + max (walkLen xk B.reverse) (walkLen xk F) ≤ lam := by
  refine ⟨(List.range' lo (k - lo)).map (fun s => circlePt e (φ s)), circlePt e (φ k),
    (List.range' (k + 1) (b - k)).map (fun s => circlePt e (φ s)), ?_, ?_⟩
  · rw [show b + 1 - lo = (k - lo) + ((b - k) + 1) by omega, ← List.range'_append, List.range'_succ]
    simp [show lo + (k - lo) = k by omega]
  · have h1 : ‖circlePt e (φ k) - z‖ ≤ 2 := by
      calc _ ≤ ‖circlePt e (φ k)‖ + ‖z‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_circlePt, hz]; norm_num
    have h2 := walkLen_reverse_range'_le e φ lo (k - lo) (fun s t h1 h2 h3 => hm s t h1 h2 (by omega))
    rw [show lo + (k - lo) = k by omega] at h2
    have h3 := walkLen_range'_le e φ (φ b) (b - k) (k + 1) (φ k) (hm k b hlk hkb le_rfl)
      (fun s hs1 hs2 => ⟨hm k s hlk (by omega) (by omega), hm s b (by omega) (by omega) le_rfl⟩)
      (fun s t hs1 hs2 hs3 => hm s t (by omega) hs2 (by omega))
    calc _ ≤ t0 + 2 + max (arcLen e (φ lo) (φ k)) (arcLen e (φ k) (φ b)) :=
          add_le_add (add_le_add le_rfl h1) (max_le_max h2 h3)
      _ ≤ lam := h

/-- Fact Mon and `Λ`: with `q` the first point after `p` and `x` a later point at offset at most `L`,
`‖q - p‖ + ‖x - q‖ ≤ ‖q - p‖ + ‖q + p‖ ≤ Λ`. -/
theorem mon_bound (e : V ≃ₗ[ℝ] ℂ) {φ0 α β : ℝ} (h0 : φ0 < α) (hαβ : α ≤ β) (hβ : β < φ0 + 2 * π)
    (hL : arcLen e φ0 β ≤ perimeter e / 2) :
    ‖circlePt e α - circlePt e φ0‖ + ‖circlePt e β - circlePt e α‖ ≤ bigLambda V := by
  have hβπ : β ≤ φ0 + π := (arcLen_le_half_iff e (by linarith) (by linarith [pi_pos])).mp hL
  have h1 := norm_sub_mono e (a := α) (s := β) (t := φ0 + π) hαβ hβπ (by linarith)
  rw [circlePt_add_pi, show -circlePt e φ0 - circlePt e α = -(circlePt e α + circlePt e φ0) by abel,
    norm_neg] at h1
  have h2 := le_bigLambda (u := circlePt e α) (v := circlePt e φ0) (norm_circlePt e α).le
    (norm_circlePt e φ0).le
  linarith

/-- A window offset is at most `L`. -/
theorem window_le {closed : Bool} {x L : ℝ} (h : if closed then x ≤ L else x < L) : x ≤ L := by
  cases closed
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact h.le
  · simpa using h

/-- The window condition is inherited by smaller offsets. -/
theorem window_mono {closed : Bool} {x y L : ℝ} (hxy : x ≤ y) (h : if closed then y ≤ L else y < L) :
    if closed then x ≤ L else x < L := by
  cases closed
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢; linarith
  · simp only [↓reduceIte] at h ⊢; linarith

/-- An offset outside the window is beyond `L` (strictly if the window is closed). -/
theorem not_window {closed : Bool} {x L : ℝ} (h : ¬ (if closed then x ≤ L else x < L)) :
    if closed then L < x else L ≤ x := by
  cases closed <;> simp_all

/-- Lemmas W2a and W3a: a side that is not bad is served in the sense of Lemma W4. Here `g1 ≥ 0`, that is
`2 + β ≤ Λ`, is a hypothesis. -/
theorem sideServed_of_not_bad (e : V ≃ₗ[ℝ] ℂ) {n : ℕ} {φ0 : ℝ} {φ : ℕ → ℝ}
    (hmono : ∀ s t, 1 ≤ s → s < t → t ≤ n - 1 → φ s < φ t)
    (hlo : ∀ s, 1 ≤ s → s ≤ n - 1 → φ0 < φ s) (hhi : ∀ s, 1 ≤ s → s ≤ n - 1 → φ s < φ0 + 2 * π)
    (closed : Bool) (hg1 : 2 + (perimeter e / 2 - bigLambda V) ≤ bigLambda V)
    (hnot : ¬ Arc.BadSide n (fun s => arcLen e φ0 (φ s)) (arcLen e φ0 (φ 1)) (bigLambda V) (perimeter e / 2)
      closed) :
    SideServed (bigLambda V) (circlePt e φ0) (sideA e φ0 φ n) (sideC e φ0 φ n closed) := by
  classical
  set Λ := bigLambda V with hΛ
  set L := perimeter e / 2 with hL
  set o : ℕ → ℝ := fun s => arcLen e φ0 (φ s) with ho
  set f : ℕ → V := fun s => circlePt e (φ s) with hf
  set p := circlePt e φ0 with hp
  have hΛL : Λ ≤ L := bigLambda_le_half_perimeter e
  have hΛ2 : 2 ≤ Λ := by linarith
  have hmono' : ∀ s t, 1 ≤ s → s ≤ t → t ≤ n - 1 → φ s ≤ φ t := fun s t h1 h2 h3 =>
    (eq_or_lt_of_le h2).elim (fun h => h ▸ le_rfl) (fun h => (hmono s t h1 h h3).le)
  have homono' : ∀ s t, 1 ≤ s → s ≤ t → t ≤ n - 1 → o s ≤ o t := fun s t h1 h2 h3 =>
    arcLen_mono e (hlo s h1 (by omega)).le (hmono' s t h1 h2 h3)
  -- `r`: the number of points at offset at most `Λ`
  obtain ⟨r, hrn, hAin, hAout⟩ : ∃ r, r ≤ n - 1 ∧ (∀ s, 1 ≤ s → s ≤ r → o s ≤ Λ) ∧
      (∀ s, r < s → s ≤ n - 1 → ¬ o s ≤ Λ) := by
    refine ⟨Nat.findGreatest (fun s => o s ≤ Λ) (n - 1), Nat.findGreatest_le _, ?_,
      fun s h1 h2 => Nat.findGreatest_is_greatest h1 h2⟩
    intro s hs1 hsr
    have hP := Nat.findGreatest_of_ne_zero rfl
      (by omega : Nat.findGreatest (fun s => o s ≤ Λ) (n - 1) ≠ 0)
    exact (homono' s _ hs1 hsr (Nat.findGreatest_le _)).trans hP
  -- `b`: the last point of the window
  obtain ⟨b, hbn, hrb, hCin, hCout⟩ : ∃ b, b ≤ n - 1 ∧ r ≤ b ∧
      (∀ s, r < s → s ≤ b → (if closed then o s ≤ L else o s < L)) ∧
      (∀ s, b < s → s ≤ n - 1 → ¬ (if closed then o s ≤ L else o s < L)) := by
    refine ⟨Nat.findGreatest (fun s => s ≤ r ∨ (if closed then o s ≤ L else o s < L)) (n - 1),
      Nat.findGreatest_le _, Nat.le_findGreatest hrn (Or.inl le_rfl), ?_,
      fun s h1 h2 h => Nat.findGreatest_is_greatest h1 h2 (Or.inr h)⟩
    intro s h1 h2
    rcases Nat.findGreatest_spec (P := fun s => s ≤ r ∨ (if closed then o s ≤ L else o s < L)) hrn
      (Or.inl le_rfl) with h | h
    · omega
    · exact window_mono (homono' s _ (by omega) h2 (Nat.findGreatest_le _)) h
  -- the two lists
  have hsideA : sideA e φ0 φ n = (List.range' 1 r).map f := by
    unfold sideA
    rw [map_succ_range_eq, show n - 1 = 0 + r + (n - 1 - r) by omega,
      filter_range'_eq _ 1 0 r (n - 1 - r)]
    · intro s h1 h2; omega
    · intro s h1 h2; exact decide_eq_true (hAin s (by omega) (by omega))
    · intro s h1 h2; exact decide_eq_false (hAout s (by omega) (by omega))
  have hsideC : sideC e φ0 φ n closed = (List.range' (r + 1) (b - r)).map f := by
    unfold sideC
    rw [map_succ_range_eq, show n - 1 = r + (b - r) + (n - 1 - b) by omega,
      filter_range'_eq _ 1 r (b - r) (n - 1 - b), Nat.add_comm 1 r]
    · intro s h1 h2
      exact decide_eq_false (fun h => absurd h.1 (not_lt.mpr (hAin s (by omega) (by omega))))
    · intro s h1 h2
      exact decide_eq_true ⟨not_le.mp (hAout s (by omega) (by omega)), hCin s (by omega) (by omega)⟩
    · intro s h1 h2
      exact decide_eq_false (fun h => hCout s (by omega) (by omega) h.2)
  rw [hsideA, hsideC]
  -- the walker
  have hwalkA : walkLen p ((List.range' 1 r).map f) ≤ Λ := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0; simp [walkLen]; linarith
    · calc _ ≤ arcLen e φ0 (φ r) := walkLen_range'_le e φ (φ r) r 1 φ0 (hlo r h0 hrn).le
            (fun s h1 h2 => ⟨(hlo s h1 (by omega)).le, hmono' s r h1 (by omega) hrn⟩)
            (fun s t h1 h2 h3 => hmono' s t h1 h2 (by omega))
        _ ≤ Λ := hAin r h0 le_rfl
  refine ⟨hwalkA, ?_⟩
  rcases Nat.eq_zero_or_pos r with hr0 | hr1
  · -- no point at offset at most `Λ`: the free robot at `p` serves the window
    subst hr0
    have hA0 : (List.range' 1 0).map f = [] := rfl
    rw [hA0]
    refine ⟨[], (List.range' (0 + 1) (b - 0)).map f, by simp, fun _ => Or.inl rfl,
      by simp [walkLen]; linarith, ?_⟩
    rcases Nat.eq_zero_or_pos b with hb0 | hb1
    · left; subst hb0; rfl
    · right
      have e2 : o 1 + arcLen e (φ 1) (φ b) = o b :=
        arcLen_add e (hlo 1 le_rfl (by omega)).le (hmono' 1 b le_rfl hb1 hbn)
      have h3 : Λ < o 1 := not_le.mp (hAout 1 (by omega) (by omega))
      have h4 : o b ≤ L := window_le (hCin b (by omega) le_rfl)
      obtain ⟨B, xk, F, hCs, hle⟩ := served_split e φ (le_refl 1) hb1
        (fun s t h1 h2 h3 => hmono' s t h1 h2 (by omega)) p (norm_circlePt e φ0) 0 Λ (by
          rw [arcLen_self, max_eq_right (arcLen_nonneg e _ _)]
          linarith)
      refine ⟨B, xk, F, ?_, hle⟩
      rw [show 0 + 1 = 1 by rfl, show b - 0 = b + 1 - 1 by omega]
      exact hCs
  · have hn1 : 1 ≤ n - 1 := by omega
    have hA1 : serverStart p ((List.range' 1 r).map f) = (f 1, ‖f 1 - p‖) := by
      obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rw [hr', List.range'_succ, List.map_cons]
      rfl
    have hAne : (List.range' 1 r).map f ≠ [] := by
      obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rw [hr', List.range'_succ, List.map_cons]
      exact List.cons_ne_nil _ _
    rw [hA1]
    have hd : ‖f 1 - p‖ ≤ o 1 := dist_le_arcLen e (hlo 1 le_rfl hn1).le
    have hmon : ∀ s, 1 ≤ s → s ≤ n - 1 → o s ≤ L → ‖f 1 - p‖ + ‖f s - f 1‖ ≤ Λ :=
      fun s h1 h2 h3 => mon_bound e (hlo 1 le_rfl hn1) (hmono' 1 s le_rfl h1 h2) (hhi s h1 h2) h3
    have hserve : ∀ lo k, 2 ≤ lo → lo ≤ k → k ≤ b → o 1 + max (o k - o lo) (o b - o k) ≤ Λ - 2 →
        ∃ (B : List V) (xk : V) (F : List V), (List.range' lo (b + 1 - lo)).map f = B ++ xk :: F ∧
          ‖f 1 - p‖ + ‖xk - f 1‖ + max (walkLen xk B.reverse) (walkLen xk F) ≤ Λ := by
      intro lo k hlo2 hlk hkb hk
      have e1 : o lo + arcLen e (φ lo) (φ k) = o k :=
        arcLen_add e (hlo lo (by omega) (by omega)).le (hmono' lo k (by omega) hlk (by omega))
      have e2 : o k + arcLen e (φ k) (φ b) = o b :=
        arcLen_add e (hlo k (by omega) (by omega)).le (hmono' k b (by omega) hkb hbn)
      apply served_split e φ hlk hkb (fun s t h1 h2 h3 => hmono' s t (by omega) h2 (by omega)) (f 1)
        (norm_circlePt e (φ 1)) _ Λ
      rw [show arcLen e (φ lo) (φ k) = o k - o lo by linarith,
        show arcLen e (φ k) (φ b) = o b - o k by linarith]
      linarith
    rcases (by omega : b = r ∨ b = r + 1 ∨ r + 2 ≤ b) with hbr | hbr | hbr
    · -- empty window
      refine ⟨[], [], by simp [hbr], fun h => absurd h hAne, by simpa using hwalkA, Or.inl rfl⟩
    · -- one window point
      refine ⟨[], [f (r + 1)], by simp [hbr], fun h => absurd h hAne, by simpa using hwalkA,
        Or.inr ⟨[], f (r + 1), [], rfl, ?_⟩⟩
      simp only [List.reverse_nil, walkLen, max_self, add_zero]
      exact hmon (r + 1) (by omega) (by omega) (window_le (hCin _ (by omega) (by omega)))
    · -- at least two window points: Lemmas W2a and W3a
      unfold Arc.BadSide at hnot
      have key : ∀ lo, Arc.splitStart (r + 1) = lo → ¬ (r + 1 = 2 ∧ b = 3) →
          ∃ k, lo ≤ k ∧ k ≤ b ∧ o 1 + max (o k - o lo) (o b - o k) ≤ Λ - 2 := by
        intro lo hlo' hab
        by_contra hk
        push Not at hk
        apply hnot
        refine ⟨r + 1, b, by omega, by omega, hbn, ?_, not_le.mp (hAout (r + 1) (by omega) (by omega)),
          hCin b (by omega) le_rfl, fun hb2 => not_window (hCout (b + 1) (by omega) (by omega)), hab, ?_⟩
        · simpa using hAin r hr1 le_rfl
        · intro k h1 h2
          rw [hlo'] at h1 ⊢
          exact hk k h1 h2
      by_cases hr2 : r = 1
      · -- Lemma W3a: the walker takes the first window point
        subst hr2
        have hwalk2 : walkLen p ((List.range' 1 1).map f ++ [f 2]) ≤ Λ := by
          simp only [show (List.range' 1 1).map f ++ [f 2] = [f 1, f 2] from rfl, walkLen, add_zero]
          exact hmon 2 (by omega) (by omega) (window_le (hCin 2 (by omega) (by omega)))
        have hC : (List.range' (1 + 1) (b - 1)).map f = [f 2] ++ (List.range' 3 (b + 1 - 3)).map f := by
          rw [show b - 1 = (b + 1 - 3) + 1 by omega, List.range'_succ]
          rfl
        rcases (by omega : b = 3 ∨ 4 ≤ b) with hb3 | hb4
        · subst hb3
          refine ⟨[f 2], [f 3], hC, fun h => absurd h hAne, hwalk2, Or.inr ⟨[], f 3, [], rfl, ?_⟩⟩
          simp only [List.reverse_nil, walkLen, max_self, add_zero]
          exact hmon 3 (by omega) (by omega) (window_le (hCin 3 (by omega) (by omega)))
        · have hsplit : Arc.splitStart (1 + 1) = 3 := by simp [Arc.splitStart]
          obtain ⟨k, hk1, hk2, hk3⟩ := key 3 hsplit (by omega)
          exact ⟨[f 2], (List.range' 3 (b + 1 - 3)).map f, hC, fun h => absurd h hAne, hwalk2,
            Or.inr (hserve 3 k (by omega) hk1 hk2 hk3)⟩
      · -- Lemma W2a: the server takes the whole window
        have hsplit : Arc.splitStart (r + 1) = r + 1 := by
          unfold Arc.splitStart; split_ifs <;> omega
        obtain ⟨k, hk1, hk2, hk3⟩ := key (r + 1) hsplit (by omega)
        refine ⟨[], (List.range' (r + 1) (b - r)).map f, by simp, fun h => absurd h hAne,
          by simpa using hwalkA, Or.inr ?_⟩
        rw [show b - r = b + 1 - (r + 1) by omega]
        exact hserve (r + 1) k (by omega) hk1 hk2 hk3

/-- Gaps of a configuration are periodic. -/
theorem gap_add_period (e : V ≃ₗ[ℝ] ℂ) {n : ℕ} {θ : ℕ → ℝ} (hper : ∀ k, θ (k + n) = θ k + 2 * π)
    (k : ℕ) : arcLen e (θ (k + n)) (θ (k + n + 1)) = arcLen e (θ k) (θ (k + 1)) := by
  rw [show k + n + 1 = (k + 1) + n by ring, hper, hper, arcLen_add_two_pi]

/-- A gap of a configuration depends only on its index modulo `n`. -/
theorem gap_mod (e : V ≃ₗ[ℝ] ℂ) {n : ℕ} {θ : ℕ → ℝ} (hper : ∀ k, θ (k + n) = θ k + 2 * π) (k : ℕ) :
    arcLen e (θ (k % n)) (θ (k % n + 1)) = arcLen e (θ k) (θ (k + 1)) := by
  conv_rhs => rw [← Nat.mod_add_div k n]
  generalize k / n = q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show k % n + n * (q + 1) = (k % n + n * q) + n by ring, gap_add_period e hper, ih]


/-- A configuration of the points of `P`, with gap 0 a largest gap. -/
theorem exists_config (hdim : Module.finrank ℝ V = 2) (P : Finset V) (hP : ∀ p ∈ P, ‖p‖ = 1)
    {n : ℕ} (hn : P.card = n) (hn1 : 1 ≤ n) :
    ∃ (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ), StrictMono θ ∧ (∀ k, θ (k + n) = θ k + 2 * π) ∧
      (∀ p, p ∈ P ↔ ∃ k < n, circlePt e (θ k) = p) ∧
      (∀ k < n, arcLen e (θ k) (θ (k + 1)) ≤ arcLen e (θ 0) (θ 1)) := by
  classical
  have hn0 : 0 < n := hn1
  let e : V ≃ₗ[ℝ] ℂ := LinearEquiv.ofFinrankEq V ℂ (by rw [hdim, Complex.finrank_real_complex])
  -- an angle in `[0, 2π)` for every point of `P`
  have hang : ∀ p : V, ∃ t : ℝ, p ∈ P → t ∈ Ico 0 (2 * π) ∧ circlePt e t = p := by
    intro p
    by_cases hp : p ∈ P
    · obtain ⟨t, ht, htp⟩ := exists_angle e p (hP p hp)
      exact ⟨t, fun _ => ⟨ht, htp⟩⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose ang hang using hang
  -- the angles in increasing order
  obtain ⟨σ, hσmono, hσI, hσP, hσsurj⟩ : ∃ σ : ℕ → ℝ, (∀ i j, i < j → j < n → σ i < σ j) ∧
      (∀ i < n, σ i ∈ Ico 0 (2 * π)) ∧ (∀ i < n, circlePt e (σ i) ∈ P) ∧
      (∀ p ∈ P, ∃ i < n, circlePt e (σ i) = p) := by
    have hSn : (P.image ang).card = n := by
      rw [Finset.card_image_of_injOn, hn]
      intro x hx y hy hxy
      rw [← (hang x hx).2, ← (hang y hy).2]
      exact congrArg (circlePt e) hxy
    set τ := (P.image ang).orderEmbOfFin hSn
    have hτ : ∀ i, ∃ p ∈ P, ang p = τ i := fun i =>
      Finset.mem_image.mp (Finset.orderEmbOfFin_mem _ hSn i)
    refine ⟨fun i => if h : i < n then τ ⟨i, h⟩ else 0, ?_, ?_, ?_, ?_⟩
    · intro i j hij hj
      simp only [hj, hij.trans hj, ↓reduceDIte]
      exact τ.strictMono (Fin.mk_lt_mk.mpr hij)
    · intro i hi
      simp only [hi, ↓reduceDIte]
      obtain ⟨p, hp, hpe⟩ := hτ ⟨i, hi⟩
      rw [← hpe]
      exact (hang p hp).1
    · intro i hi
      simp only [hi, ↓reduceDIte]
      obtain ⟨p, hp, hpe⟩ := hτ ⟨i, hi⟩
      rw [← hpe, (hang p hp).2]
      exact hp
    · intro p hp
      have hmem : ang p ∈ Set.range τ := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem ang hp)
      obtain ⟨i, hi⟩ := hmem
      refine ⟨i.val, i.isLt, ?_⟩
      simp only [i.isLt, ↓reduceDIte, Fin.eta, hi]
      exact (hang p hp).2
  -- the periodic extension
  obtain ⟨α, hα⟩ : ∃ α : ℕ → ℝ, ∀ k, α k = σ (k % n) + 2 * π * ((k / n : ℕ) : ℝ) := ⟨_, fun k => rfl⟩
  have hαper : ∀ k, α (k + n) = α k + 2 * π := by
    intro k
    rw [hα, hα, Nat.add_mod_right, Nat.add_div_right k hn0]
    push_cast
    ring
  have hαpt : ∀ k, circlePt e (α k) = circlePt e (σ (k % n)) := by
    intro k
    rw [hα, show 2 * π * ((k / n : ℕ) : ℝ) = ((k / n : ℕ) : ℝ) * (2 * π) by ring]
    exact (show Function.Periodic (circlePt e) (2 * π) from circlePt_add_two_pi e).nat_mul _ _
  have hαmono : StrictMono α := by
    apply strictMono_nat_of_lt_succ
    intro k
    obtain ⟨q, rr, hrr, rfl⟩ : ∃ q rr, rr < n ∧ k = n * q + rr :=
      ⟨k / n, k % n, Nat.mod_lt _ hn0, (Nat.div_add_mod k n).symm⟩
    have e1 : (n * q + rr) % n = rr := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrr]
    have e2 : (n * q + rr) / n = q := by rw [Nat.mul_add_div hn0, Nat.div_eq_of_lt hrr, add_zero]
    rw [hα, hα, e1, e2]
    rcases Nat.lt_or_ge (rr + 1) n with h | h
    · have e3 : (n * q + rr + 1) % n = rr + 1 := by
        rw [add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
      have e4 : (n * q + rr + 1) / n = q := by
        rw [add_assoc, Nat.mul_add_div hn0, Nat.div_eq_of_lt h, add_zero]
      rw [e3, e4]
      linarith [hσmono rr (rr + 1) (Nat.lt_succ_self rr) h]
    · have hrr' : n * q + rr + 1 = n * (q + 1) := by rw [add_assoc, show rr + 1 = n by omega]; ring
      rw [hrr', Nat.mul_mod_right, Nat.mul_div_cancel_left _ hn0]
      push_cast
      linarith [(hσI rr hrr).2, (hσI 0 hn0).1]
  -- the largest gap
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image (Finset.range n)
    (fun k => arcLen e (α k) (α (k + 1))) ⟨0, Finset.mem_range.mpr hn0⟩
  refine ⟨e, fun k => α (k + j), fun a b hab => hαmono (by omega), ?_, ?_, ?_⟩
  · intro k
    change α (k + n + j) = α (k + j) + 2 * π
    rw [show k + n + j = (k + j) + n by ring]
    exact hαper _
  · intro p
    constructor
    · intro hp
      obtain ⟨i, hi, hip⟩ := hσsurj p hp
      have hjn : j < n := Finset.mem_range.mp hj
      refine ⟨(i + (n - j)) % n, Nat.mod_lt _ hn0, ?_⟩
      change circlePt e (α ((i + (n - j)) % n + j)) = p
      rw [hαpt, Nat.mod_add_mod, show i + (n - j) + j = i + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hi, hip]
    · rintro ⟨k, -, rfl⟩
      change circlePt e (α (k + j)) ∈ P
      rw [hαpt]
      exact hσP _ (Nat.mod_lt _ hn0)
  · intro k _
    change arcLen e (α (k + j)) (α (k + 1 + j)) ≤ arcLen e (α (0 + j)) (α (1 + j))
    rw [show k + 1 + j = (k + j) + 1 by ring, zero_add, add_comm 1 j, ← gap_mod e hαper (k + j)]
    exact hjmax _ (Finset.mem_range.mpr (Nat.mod_lt _ hn0))

/-- Offsets along a configuration are sums of gaps (counterclockwise side). -/
theorem arcLen_eq_offCcw (e : V ≃ₗ[ℝ] ℂ) {n : ℕ} (hn : 1 ≤ n) {θ : ℕ → ℝ} (hθ : StrictMono θ)
    (hper : ∀ k, θ (k + n) = θ k + 2 * π) {i : ℕ} (hi : i < n) (s : ℕ) :
    arcLen e (θ i) (θ (i + s)) = Arc.offCcw n (fun k => arcLen e (θ k) (θ (k + 1))) i s := by
  induction s with
  | zero => simp [Arc.offCcw, arcLen_self]
  | succ s ih =>
    have h1 : θ i ≤ θ (i + s) := hθ.monotone (by omega)
    have h2 : θ (i + s) ≤ θ (i + s + 1) := hθ.monotone (by omega)
    rw [show i + (s + 1) = i + s + 1 by ring, ← arcLen_add e h1 h2, ih]
    simp only [Arc.offCcw, Finset.sum_range_succ, gap_mod e hper]

/-- The summand of `offCw` with index `l < n` is the gap starting at point `i + n - (l + 1)`. -/
theorem gap_cw_index (e : V ≃ₗ[ℝ] ℂ) {n : ℕ} {θ : ℕ → ℝ} (hper : ∀ k, θ (k + n) = θ k + 2 * π)
    (i l : ℕ) (hl : l < n) :
    arcLen e (θ ((i + n - (l + 1) % n) % n)) (θ ((i + n - (l + 1) % n) % n + 1)) =
      arcLen e (θ (i + n - (l + 1))) (θ (i + n - (l + 1) + 1)) := by
  rw [gap_mod e hper]
  rcases Nat.lt_or_ge (l + 1) n with h | h
  · rw [Nat.mod_eq_of_lt h]
  · have h' : l + 1 = n := by omega
    rw [h', Nat.mod_self, Nat.sub_zero, Nat.add_sub_cancel, gap_add_period e hper]


/-- Offsets on the clockwise side, through the reflected parametrization. -/
theorem arcLen_conj_eq_offCw (e : V ≃ₗ[ℝ] ℂ) {n : ℕ} (hn : 1 ≤ n) {θ : ℕ → ℝ} (hθ : StrictMono θ)
    (hper : ∀ k, θ (k + n) = θ k + 2 * π) {i : ℕ} (hi : i < n) {s : ℕ} (hs : s ≤ n) :
    arcLen (e.trans conjL) (-θ i) (2 * π - θ (i + n - s)) =
      Arc.offCw n (fun k => arcLen e (θ k) (θ (k + 1))) i s := by
  have hle : θ (i + n - s) ≤ θ (i + n) := hθ.monotone (by omega)
  rw [hper] at hle
  rw [arcLen_conj e (by linarith), neg_neg, neg_sub, ← arcLen_add_two_pi e, sub_add_cancel, ← hper]
  clear hle
  induction s with
  | zero => simp [Arc.offCw, arcLen_self]
  | succ s ih =>
    have h1 : θ (i + n - (s + 1)) ≤ θ (i + n - s) := hθ.monotone (by omega)
    have h2 : θ (i + n - s) ≤ θ (i + n) := hθ.monotone (by omega)
    rw [← arcLen_add e h1 h2, ih (by omega)]
    simp only [Arc.offCw, Finset.sum_range_succ]
    rw [gap_cw_index e hper i s (by omega), show i + n - (s + 1) + 1 = i + n - s by omega]
    ring


/-- Membership in the indices `1, ..., m` of a side. -/
theorem mem_map_succ_range {s m : ℕ} (h1 : 1 ≤ s) (h2 : s ≤ m) : s ∈ (List.range m).map (· + 1) :=
  List.mem_map.mpr ⟨s - 1, List.mem_range.mpr (by omega), by omega⟩

/-- A point at offset at most `Λ` lies in `sideA`. -/
theorem mem_sideA_of (e : V ≃ₗ[ℝ] ℂ) (φ0 : ℝ) (φ : ℕ → ℝ) (n : ℕ) {s : ℕ} (hs1 : 1 ≤ s)
    (hsn : s ≤ n - 1) (h : arcLen e φ0 (φ s) ≤ bigLambda V) : circlePt e (φ s) ∈ sideA e φ0 φ n := by
  unfold sideA
  exact List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨mem_map_succ_range hs1 hsn, decide_eq_true h⟩, rfl⟩

/-- A point at offset in the window lies in `sideC`. -/
theorem mem_sideC_of (e : V ≃ₗ[ℝ] ℂ) (φ0 : ℝ) (φ : ℕ → ℝ) (n : ℕ) (closed : Bool) {s : ℕ} (hs1 : 1 ≤ s)
    (hsn : s ≤ n - 1) (h : bigLambda V < arcLen e φ0 (φ s) ∧
      (if closed then arcLen e φ0 (φ s) ≤ perimeter e / 2 else arcLen e φ0 (φ s) < perimeter e / 2)) :
    circlePt e (φ s) ∈ sideC e φ0 φ n closed := by
  unfold sideC
  exact List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨mem_map_succ_range hs1 hsn, decide_eq_true h⟩, rfl⟩


/-- Every other point of the configuration lies on one of the two sides of point `i`: in `sideA` or `sideC`
(closed) of the counterclockwise side, or in `sideA` or `sideC` (open) of the clockwise side. -/
theorem mem_sides (e : V ≃ₗ[ℝ] ℂ) {n : ℕ} (hn : 1 ≤ n) {θ : ℕ → ℝ} (hθ : StrictMono θ)
    (hper : ∀ k, θ (k + n) = θ k + 2 * π) {i : ℕ} (hi : i < n) {k : ℕ} (hk : k < n) (hki : k ≠ i)
    (hlam : bigLambda V ≤ perimeter e / 2) :
    let q := circlePt e (θ k)
    q ∈ sideA e (θ i) (fun s => θ (i + s)) n ∨ q ∈ sideC e (θ i) (fun s => θ (i + s)) n true ∨
      q ∈ sideA (e.trans conjL) (-θ i) (fun s => 2 * π - θ (i + n - s)) n ∨
      q ∈ sideC (e.trans conjL) (-θ i) (fun s => 2 * π - θ (i + n - s)) n false := by
  intro q
  -- the index of the point `k` on the counterclockwise side of `i`
  obtain ⟨s, hs1, hsn, hθs⟩ : ∃ s, 1 ≤ s ∧ s ≤ n - 1 ∧ circlePt e (θ (i + s)) = q := by
    rcases Nat.lt_or_gt_of_ne hki with h | h
    · refine ⟨k + n - i, by omega, by omega, ?_⟩
      rw [show i + (k + n - i) = k + n by omega, hper, circlePt_add_two_pi]
    · exact ⟨k - i, by omega, by omega, by rw [show i + (k - i) = k by omega]⟩
  have hφ0 : θ i ≤ θ (i + s) := hθ.monotone (by omega)
  have hφ1 : θ (i + s) ≤ θ i + 2 * π := by rw [← hper]; exact hθ.monotone (by omega)
  -- the same point on the clockwise side, index `n - s`
  have hidx : i + n - (n - s) = i + s := by omega
  have hq' : circlePt (e.trans conjL) (2 * π - θ (i + n - (n - s))) = q := by
    rw [circlePt_conj, hidx, neg_sub, ← hθs, ← circlePt_add_two_pi e (θ (i + s) - 2 * π), sub_add_cancel]
  -- the two offsets add up to the perimeter
  have hsum : arcLen e (θ i) (θ (i + s)) + arcLen (e.trans conjL) (-θ i) (2 * π - θ (i + n - (n - s))) =
      perimeter e := by
    rw [hidx, arcLen_conj e (by linarith), neg_neg, neg_sub,
      ← arcLen_add_two_pi e (θ (i + s) - 2 * π) (θ i), sub_add_cancel, arcLen_add e hφ0 hφ1, arcLen_full]
  by_cases hA : arcLen e (θ i) (θ (i + s)) ≤ bigLambda V
  · left
    rw [← hθs]
    exact mem_sideA_of e _ (fun s => θ (i + s)) n hs1 hsn hA
  by_cases hC : arcLen e (θ i) (θ (i + s)) ≤ perimeter e / 2
  · right; left
    rw [← hθs]
    exact mem_sideC_of e _ (fun s => θ (i + s)) n true hs1 hsn ⟨not_le.mp hA, by simpa using hC⟩
  right; right
  have hs'1 : 1 ≤ n - s := by omega
  have hs'n : n - s ≤ n - 1 := by omega
  by_cases hA' : arcLen (e.trans conjL) (-θ i) (2 * π - θ (i + n - (n - s))) ≤ bigLambda V
  · left
    rw [← hq']
    exact mem_sideA_of (e.trans conjL) _ (fun s => 2 * π - θ (i + n - s)) n hs'1 hs'n hA'
  · right
    rw [← hq']
    refine mem_sideC_of (e.trans conjL) _ (fun s => 2 * π - θ (i + n - s)) n false hs'1 hs'n
      ⟨not_le.mp hA', ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, perimeter_conj]
    linarith


end FreezeTag
