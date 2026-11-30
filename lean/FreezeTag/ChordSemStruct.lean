import FreezeTag.ChordSem

open Real Set

set_option linter.unusedSectionVars false

noncomputable section

namespace FreezeTag

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

namespace Chord

open FreezeTag.Lin

/-! Meaning of the chord systems: structure rows. -/

namespace StructAux

/-! ### Values of the forms -/

theorem val_ge (a b : Form) (s : Bool) (x : ℕ → ℝ) : (ge a b s).val x = evalF a x - evalF b x := by
  simp only [Row.val, ge, Form.sub, evalF, dot_addScaled]
  push_cast
  ring

theorem holds_ge_true (a b : Form) (x : ℕ → ℝ) : (ge a b true).Holds x ↔ evalF b x < evalF a x := by
  have hs : (ge a b true).strict = true := rfl
  rw [Row.Holds, hs, ite_eq_left rfl, val_ge, sub_pos]

theorem holds_ge_false (a b : Form) (x : ℕ → ℝ) : (ge a b false).Holds x ↔ evalF b x ≤ evalF a x := by
  have hs : (ge a b false).strict = false := rfl
  rw [Row.Holds, hs, ite_eq_right (show ¬(false = true) by decide), val_ge, sub_nonneg]

theorem evalF_add (a b : Form) (x : ℕ → ℝ) : evalF (a.add b) x = evalF a x + evalF b x := by
  simp only [evalF, Form.add, dot_addScaled]
  push_cast
  ring

theorem evalF_sub (a b : Form) (x : ℕ → ℝ) : evalF (a.sub b) x = evalF a x - evalF b x := by
  simp only [evalF, Form.sub, dot_addScaled]
  push_cast
  ring

theorem evalF_smul (s : ℤ) (a : Form) (x : ℕ → ℝ) : evalF (Form.smul s a) x = s * evalF a x := by
  simp only [evalF, Form.smul, dot_addScaled_nil]
  push_cast
  ring

theorem evalF_cnst (c : ℤ) (x : ℕ → ℝ) : evalF (Form.cnst c) x = c := by
  simp [evalF, Form.cnst, dot]

theorem evalF_zero (x : ℕ → ℝ) : evalF Form.zero x = 0 := by
  simp [evalF, Form.zero, dot]

theorem evalF_var (k : ℕ) (x : ℕ → ℝ) : evalF (Form.var k) x = 10000 * x k := by
  show dot (List.replicate k 0 ++ [D]) x + ((0 : ℤ) : ℝ) = 10000 * x k
  rw [Arc.dot_replicate_zero_append]
  simp [dot, D]

theorem evalF_formL (P : Params) (x : ℕ → ℝ) :
    evalF (formL P) x = 10000 * ((∑ k ∈ Finset.range P.n, x k) / 2) := by
  have hD : D / 2 = 5000 := by decide
  simp only [evalF, formL, Arc.dot_replicate, hD]
  push_cast
  ring

theorem evalF_foldr_var (g : ℕ → ℕ) (l : List ℕ) (x : ℕ → ℝ) :
    evalF (l.foldr (fun q f => (Form.var (g q)).add f) Form.zero) x =
      10000 * (l.map (fun q => x (g q))).sum := by
  induction l with
  | nil => simp [evalF_zero]
  | cons a l ih => rw [List.foldr_cons, evalF_add, evalF_var, ih, List.map_cons, List.sum_cons]; ring

theorem evalF_ccw (P : Params) (x : ℕ → ℝ) (i k : ℕ) :
    evalF (ccw P i k) x = 10000 * ∑ q ∈ Finset.range k, x ((i + q) % P.n) := by
  rw [ccw, evalF_foldr_var (fun q => (i + q) % P.n), Arc.list_sum_map_range]

/-! ### The point of the search -/

theorem chordX_gap (P : Params) (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) {k : ℕ} (hk : k < P.n) :
    chordX P e θ k = arcLen e (θ k) (θ (k + 1)) := by
  simp [chordX, hk]

theorem chordX_beta (P : Params) (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) :
    chordX P e θ P.n = perimeter e / 2 - bigLambda V := by
  simp [chordX]

theorem evalF_ccw_chordX (P : Params) (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) (hc : Config e P.n θ) (hn : 1 ≤ P.n)
    {i : ℕ} (hi : i < P.n) (k : ℕ) :
    evalF (ccw P i k) (chordX P e θ) = 10000 * arcLen e (θ i) (θ (i + k)) := by
  rw [evalF_ccw, arcLen_eq_offCcw e hn hc.mono hc.per hi k, Arc.offCcw]
  congr 1
  exact Finset.sum_congr rfl fun q _ => chordX_gap P e θ (Nat.mod_lt _ (by omega))

theorem evalF_formL_chordX (P : Params) (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) (hc : Config e P.n θ)
    (hn : 1 ≤ P.n) : evalF (formL P) (chordX P e θ) = 10000 * (perimeter e / 2) := by
  have h := arcLen_eq_offCcw e hn hc.mono hc.per (i := 0) (by omega) P.n
  rw [hc.per 0, arcLen_full, Arc.offCcw] at h
  rw [evalF_formL, h]
  congr 2
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [zero_add, Nat.mod_eq_of_lt (Finset.mem_range.mp hk), chordX_gap P e θ (Finset.mem_range.mp hk)]

theorem evalF_formLam_chordX (P : Params) (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) (hc : Config e P.n θ)
    (hn : 1 ≤ P.n) : evalF (formLam P) (chordX P e θ) = 10000 * bigLambda V := by
  rw [formLam, evalF_sub, evalF_formL_chordX P e θ hc hn, formB, evalF_var, chordX_beta]
  ring

/-! ### The 2n points -/

theorem pt_lt (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) {n a : ℕ} (h : a < n) : pt e θ n a = circlePt e (θ a) :=
  ite_eq_left h

theorem pt_add (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) (n j : ℕ) : pt e θ n (n + j) = -circlePt e (θ j) := by
  unfold pt
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem pt_antipode (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) {n c : ℕ} (hc : c < 2 * n) :
    pt e θ n ((c + n) % (2 * n)) = -pt e θ n c := by
  by_cases h : c < n
  · rw [Nat.mod_eq_of_lt (by omega : c + n < 2 * n), add_comm c n, pt_add, pt_lt e θ h]
  · obtain ⟨d, rfl⟩ : ∃ d, c = n + d := ⟨c - n, by omega⟩
    have h1 : (n + d + n) % (2 * n) = d := by
      rw [show n + d + n = d + 2 * n by ring, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, pt_lt e θ (by omega), pt_add, neg_neg]

theorem circlePt_mod (e : V ≃ₗ[ℝ] ℂ) {n : ℕ} {θ : ℕ → ℝ} (hper : ∀ k, θ (k + n) = θ k + 2 * π) (a : ℕ) :
    circlePt e (θ (a % n)) = circlePt e (θ a) := by
  conv_rhs => rw [← Nat.mod_add_div a n]
  generalize a / n = q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show a % n + n * (q + 1) = (a % n + n * q) + n by ring, hper, circlePt_add_two_pi, ih]

/-! ### Lists -/

theorem getD_map_range {α : Type*} (f : ℕ → α) {n t : ℕ} (d : α) (ht : t < n) :
    ((List.range n).map f).getD t d = f t := by
  rw [List.getD_eq_getElem _ _ (by simpa using ht)]
  simp

theorem mem_pairs {m : ℕ} {ab : ℕ × ℕ} (h : ab ∈ pairs m) : ab.1 < ab.2 ∧ ab.2 < m := by
  simp only [pairs, List.mem_flatMap, List.mem_filterMap, List.mem_range] at h
  obtain ⟨a, _, b, hb, hab⟩ := h
  split_ifs at hab with h'
  · obtain rfl := Option.some.inj hab
    exact ⟨h', hb⟩

theorem allHold_append {a b : List Row} {x : ℕ → ℝ} (ha : AllHold a x) (hb : AllHold b x) :
    AllHold (a ++ b) x := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  exacts [ha r h, hb r h]

theorem chain_list_eq (l : List ℕ) {k r m : ℕ} (hkr : k + 1 ≤ r) :
    (l.take r).drop (k + 1) ++ (l.drop r).take m = (l.drop (k + 1)).take (r - (k + 1) + m) := by
  rw [List.drop_take, List.take_add, List.drop_drop, show k + 1 + (r - (k + 1)) = r by omega]

theorem ite_closed {x L : ℝ} (h : if true = true then x ≤ L else x < L) : x ≤ L := by simpa using h

theorem ite_closed_not {x L : ℝ} (h : ¬ (if true = true then x ≤ L else x < L)) : L < x := by
  simpa using h

theorem ite_open {x L : ℝ} (h : if false = true then x ≤ L else x < L) : x < L := by simpa using h

theorem ite_open_not {x L : ℝ} (h : ¬ (if false = true then x ≤ L else x < L)) : L ≤ x := by
  simpa using h

/-! ### The structure of the generator, piece by piece -/

def ptsL (P : Params) (i side : ℕ) : List ℕ := (List.range (P.n - 1)).map (fun k =>
  if side = 0 then (i + (k + 1)) % P.n else (i + P.n - (k + 1)) % P.n)

def oL (P : Params) (i side : ℕ) : List Form := (List.range (P.n - 1)).map (fun k =>
  if side = 0 then ccw P i (k + 1) else (((formL P).add (formL P)).sub (ccw P i (P.n - (k + 1)))))

def offsR (P : Params) (i side r m : ℕ) : List Row :=
  (if 1 ≤ r then [ge (formLam P) ((oL P i side).getD (r - 1) Form.zero) true] else []) ++
  [ge ((oL P i side).getD r Form.zero) (formLam P) true,
   ge (formL P) ((oL P i side).getD (r + m - 1) Form.zero) true] ++
  (if r + m ≤ P.n - 2 then [ge ((oL P i side).getD (r + m) Form.zero) (formL P) true] else [])

def earcR (P : Params) (i side r m : ℕ) : List Row := (List.range (P.n - 1)).map (fun t =>
  if t + 1 ≤ r + m then
    ge ((formL P).sub ((oL P i side).getD t Form.zero)) (dist P i (P.n + (ptsL P i side).getD t 0)) false
  else ge (((oL P i side).getD t Form.zero).sub (formL P)) (dist P i (P.n + (ptsL P i side).getD t 0)) false)

def chainsR (P : Params) (i side r m : ℕ) : List Row :=
  chainRows P i ((ptsL P i side).take r ++ ((ptsL P i side).drop r).take m) ++
  (((ptsL P i side).take r).zipIdx.flatMap (fun al => chainRows P al.1
    (((ptsL P i side).take r).drop (al.2 + 1) ++ ((ptsL P i side).drop r).take m ++ [P.n + i])))

def mkStruct (P : Params) (i side r m : ℕ) : Struct :=
  ⟨side, r, m, (ptsL P i side).take r, ((ptsL P i side).drop r).take m,
    offsR P i side r m ++ earcR P i side r m ++ chainsR P i side r m⟩

theorem structures_eq (P : Params) (i : ℕ) : structures P i = [0, 1].flatMap (fun side =>
    (List.range (P.n - 2)).flatMap (fun r =>
      ((List.range P.n).filter (fun m => 2 ≤ m ∧ m < P.n - r)).map (fun m => mkStruct P i side r m))) :=
  rfl

theorem mkStruct_mem (P : Params) (i : ℕ) {side r m : ℕ} (hs : side < 2) (hm2 : 2 ≤ m)
    (hrm : r + m < P.n) : mkStruct P i side r m ∈ structures P i := by
  rw [structures_eq]
  refine List.mem_flatMap.mpr ⟨side, by interval_cases side <;> simp, ?_⟩
  refine List.mem_flatMap.mpr ⟨r, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩, rfl⟩
  simp only [decide_eq_true_eq]
  omega

/-! ### A side in a parametrization -/

/-- A side of point `i` in the parametrization `es`: the angle `φ0` of the point and the angles `φ s` of the
other points, and the values of the generator's point labels and offset forms. -/
structure SideData (P : Params) (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) (i side : ℕ) (es : V ≃ₗ[ℝ] ℂ) (φ0 : ℝ)
    (φ : ℕ → ℝ) : Prop where
  mono : ∀ s t, 1 ≤ s → s ≤ t → t ≤ P.n - 1 → φ s ≤ φ t
  lo : ∀ s, 1 ≤ s → s ≤ P.n - 1 → φ0 < φ s
  hi : ∀ s, 1 ≤ s → s ≤ P.n - 1 → φ s < φ0 + 2 * π
  pts : ∀ t, t < P.n - 1 → (ptsL P i side).getD t 0 < P.n ∧
    pt e θ P.n ((ptsL P i side).getD t 0) = circlePt es (φ (t + 1))
  pti : pt e θ P.n i = circlePt es φ0
  off : ∀ t, t < P.n - 1 →
    evalF ((oL P i side).getD t Form.zero) (chordX P e θ) = 10000 * arcLen es φ0 (φ (t + 1))
  L : evalF (formL P) (chordX P e θ) = 10000 * (perimeter es / 2)
  lam : evalF (formLam P) (chordX P e θ) = 10000 * bigLambda V

/-- The points `A` and `W` of a side and the prefix structure of its offsets. -/
theorem side_prefix (es : V ≃ₗ[ℝ] ℂ) {n : ℕ} {φ0 : ℝ} {φ : ℕ → ℝ}
    (hmono' : ∀ s t, 1 ≤ s → s ≤ t → t ≤ n - 1 → φ s ≤ φ t)
    (hlo : ∀ s, 1 ≤ s → s ≤ n - 1 → φ0 ≤ φ s) (closed : Bool) :
    ∃ r m, (sideA es φ0 φ n).length = r ∧ (sideC es φ0 φ n closed).length = m ∧ r + m ≤ n - 1 ∧
      (∀ s, 1 ≤ s → s ≤ r → arcLen es φ0 (φ s) ≤ bigLambda V) ∧
      (∀ s, r < s → s ≤ n - 1 → ¬ arcLen es φ0 (φ s) ≤ bigLambda V) ∧
      (∀ s, r < s → s ≤ r + m → (if closed then arcLen es φ0 (φ s) ≤ perimeter es / 2
        else arcLen es φ0 (φ s) < perimeter es / 2)) ∧
      (∀ s, r + m < s → s ≤ n - 1 → ¬ (if closed then arcLen es φ0 (φ s) ≤ perimeter es / 2
        else arcLen es φ0 (φ s) < perimeter es / 2)) := by
  classical
  set Λ := bigLambda V with hΛ
  set L := perimeter es / 2 with hL
  set o : ℕ → ℝ := fun s => arcLen es φ0 (φ s) with ho
  set f : ℕ → V := fun s => circlePt es (φ s) with hf
  have homono' : ∀ s t, 1 ≤ s → s ≤ t → t ≤ n - 1 → o s ≤ o t := fun s t h1 h2 h3 =>
    arcLen_mono es (hlo s h1 (by omega)) (hmono' s t h1 h2 h3)
  obtain ⟨r, hrn, hAin, hAout⟩ : ∃ r, r ≤ n - 1 ∧ (∀ s, 1 ≤ s → s ≤ r → o s ≤ Λ) ∧
      (∀ s, r < s → s ≤ n - 1 → ¬ o s ≤ Λ) := by
    refine ⟨Nat.findGreatest (fun s => o s ≤ Λ) (n - 1), Nat.findGreatest_le _, ?_,
      fun s h1 h2 => Nat.findGreatest_is_greatest h1 h2⟩
    intro s hs1 hsr
    have hP := Nat.findGreatest_of_ne_zero rfl
      (by omega : Nat.findGreatest (fun s => o s ≤ Λ) (n - 1) ≠ 0)
    exact (homono' s _ hs1 hsr (Nat.findGreatest_le _)).trans hP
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
  have hsideA : sideA es φ0 φ n = (List.range' 1 r).map f := by
    unfold sideA
    rw [map_succ_range_eq, show n - 1 = 0 + r + (n - 1 - r) by omega,
      filter_range'_eq _ 1 0 r (n - 1 - r)]
    · intro s h1 h2; omega
    · intro s h1 h2; exact decide_eq_true (hAin s (by omega) (by omega))
    · intro s h1 h2; exact decide_eq_false (hAout s (by omega) (by omega))
  have hsideC : sideC es φ0 φ n closed = (List.range' (r + 1) (b - r)).map f := by
    unfold sideC
    rw [map_succ_range_eq, show n - 1 = r + (b - r) + (n - 1 - b) by omega,
      filter_range'_eq _ 1 r (b - r) (n - 1 - b), Nat.add_comm 1 r]
    · intro s h1 h2
      exact decide_eq_false (fun h => absurd h.1 (not_lt.mpr (hAin s (by omega) (by omega))))
    · intro s h1 h2
      exact decide_eq_true ⟨not_le.mp (hAout s (by omega) (by omega)), hCin s (by omega) (by omega)⟩
    · intro s h1 h2
      exact decide_eq_false (fun h => hCout s (by omega) (by omega) h.2)
  refine ⟨r, b - r, by rw [hsideA, List.length_map, List.length_range'],
    by rw [hsideC, List.length_map, List.length_range'], by omega, hAin, hAout,
    fun s h1 h2 => hCin s h1 (by omega), fun s h1 h2 => hCout s (by omega) h2⟩

/-! ### The rows of a structure -/

/-- Mon and flat-midpoint rows of a chain in order on a half from `u`. -/
theorem chainRows_hold (P : Params) (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) (hn : 2 ≤ P.n) (es : V ≃ₗ[ℝ] ℂ)
    (u : ℕ) (chain : List ℕ) (α : ℝ) (f : ℕ → ℝ) (hu : u < 2 * P.n) (hpu : pt e θ P.n u = circlePt es α)
    (hc : ∀ t (ht : t < chain.length), chain[t] < 2 * P.n ∧ pt e θ P.n chain[t] = circlePt es (f t))
    (hmono : ∀ s t, s ≤ t → t < chain.length → f s ≤ f t)
    (hlo : ∀ t, t < chain.length → α ≤ f t) (hhi : ∀ t, t < chain.length → f t ≤ α + π) :
    AllHold (chainRows P u chain) (chordX P e θ) := by
  intro row hr
  unfold chainRows at hr
  simp only [List.mem_append, List.mem_flatMap] at hr
  rcases hr with ⟨vw, hvw, hrow⟩ | ⟨ab, hab, hrow⟩
  · obtain ⟨t, ht, hvt⟩ := List.mem_iff_getElem.mp hvw
    have hlen : (chain.zip chain.tail).length = chain.length - 1 := by simp
    have ht1 : t + 1 < chain.length := by omega
    have hvw' : vw = (chain[t], chain[t + 1]) := by rw [← hvt]; simp
    subst hvw'
    split_ifs at hrow
    · rw [List.mem_singleton] at hrow
      subst hrow
      obtain ⟨hb1, hp1⟩ := hc t (by omega)
      obtain ⟨hb2, hp2⟩ := hc (t + 1) ht1
      rw [holds_ge_false, dist_eval P e θ hn hu hb1, dist_eval P e θ hn hu hb2, hp1, hp2, hpu]
      have := norm_sub_mono es (hlo t (by omega)) (hmono t (t + 1) (by omega) ht1) (hhi (t + 1) ht1)
      linarith
    · simp at hrow
  · obtain ⟨hab1, hab2⟩ := mem_pairs hab
    have ha : ab.1 < chain.length := by omega
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hab2] at hrow
    split_ifs at hrow
    · rw [List.mem_singleton] at hrow
      subst hrow
      obtain ⟨hb1, hp1⟩ := hc ab.1 ha
      obtain ⟨hb2, hp2⟩ := hc ab.2 hab2
      have hb3 : (chain[ab.2] + P.n) % (2 * P.n) < 2 * P.n := Nat.mod_lt _ (by omega)
      rw [holds_ge_false, evalF_add, evalF_add, evalF_add, evalF_smul, evalF_cnst,
        dist_eval P e θ hn hu hb1, dist_eval P e θ hn hb1 hb2, dist_eval P e θ hn hu hb3,
        dist_eval P e θ hn hu hb2, pt_antipode e θ hb2, hp1, hp2, hpu]
      have hfm := flat_midpoint es (hlo ab.1 ha) (hmono ab.1 ab.2 hab1.le hab2) (hhi ab.2 hab2)
      have hneg : ‖-circlePt es (f ab.2) - circlePt es α‖ = ‖circlePt es α + circlePt es (f ab.2)‖ := by
        rw [show -circlePt es (f ab.2) - circlePt es α = -(circlePt es α + circlePt es (f ab.2)) by abel,
          norm_neg]
      have hD : ((4 * D : ℤ) : ℝ) = 40000 := by norm_num [D]
      rw [hneg, hD]
      push_cast
      linarith
    · simp at hrow

section rows

variable {P : Params} {e : V ≃ₗ[ℝ] ℂ} {θ : ℕ → ℝ} {i side : ℕ} {es : V ≃ₗ[ℝ] ℂ} {φ0 : ℝ} {φ : ℕ → ℝ}

theorem offs_hold (S : SideData P e θ i side es φ0 φ) {r m : ℕ} (hm : 2 ≤ m) (hrm : r + m ≤ P.n - 1)
    (h1 : 1 ≤ r → arcLen es φ0 (φ r) < bigLambda V)
    (h2 : bigLambda V < arcLen es φ0 (φ (r + 1)))
    (h3 : arcLen es φ0 (φ (r + m)) < perimeter es / 2)
    (h4 : r + m ≤ P.n - 2 → perimeter es / 2 < arcLen es φ0 (φ (r + m + 1))) :
    AllHold (offsR P i side r m) (chordX P e θ) := by
  intro row hr
  simp only [offsR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (hr | rfl | rfl) | hr
  · split_ifs at hr with hr1
    · rw [List.mem_singleton] at hr
      subst hr
      rw [holds_ge_true, S.lam, S.off (r - 1) (by omega), Nat.sub_add_cancel hr1]
      linarith [h1 hr1]
    · simp at hr
  · rw [holds_ge_true, S.lam, S.off r (by omega)]
    linarith
  · rw [holds_ge_true, S.L, S.off (r + m - 1) (by omega), show r + m - 1 + 1 = r + m by omega]
    linarith
  · split_ifs at hr with hr1
    · rw [List.mem_singleton] at hr
      subst hr
      rw [holds_ge_true, S.L, S.off (r + m) (by omega)]
      linarith [h4 hr1]
    · simp at hr

theorem earc_hold (hn : 2 ≤ P.n) (hi : i < P.n) (S : SideData P e θ i side es φ0 φ) {r m : ℕ}
    (hang : ∀ s, 1 ≤ s → s ≤ r + m → φ s ≤ φ0 + π)
    (h6 : ∀ s, r + m < s → s ≤ P.n - 1 → perimeter es / 2 ≤ arcLen es φ0 (φ s)) :
    AllHold (earcR P i side r m) (chordX P e θ) := by
  intro row hr
  simp only [earcR, List.mem_map, List.mem_range] at hr
  obtain ⟨t, ht, rfl⟩ := hr
  obtain ⟨hj, hpj⟩ := S.pts t ht
  have hlo := S.lo (t + 1) (by omega) (by omega)
  have hhi := S.hi (t + 1) (by omega) (by omega)
  have hdist : evalF (dist P i (P.n + (ptsL P i side).getD t 0)) (chordX P e θ) =
      10000 * ‖circlePt es (φ0 + π) - circlePt es (φ (t + 1))‖ := by
    rw [dist_eval P e θ hn (by omega) (by omega), pt_add, ← pt_lt e θ hj, hpj, S.pti, circlePt_add_pi]
    congr 2
    abel
  have hhalf := arcLen_half es φ0
  split_ifs with htm
  · rw [holds_ge_false, evalF_sub, S.L, S.off t ht, hdist]
    have hang' := hang (t + 1) (by omega) htm
    have hd := dist_le_arcLen es hang'
    have hadd := arcLen_add es hlo.le hang'
    linarith
  · rw [holds_ge_false, evalF_sub, S.L, S.off t ht, hdist]
    have hL := h6 (t + 1) (by omega) (by omega)
    have hge : φ0 + π ≤ φ (t + 1) := by
      by_contra hcon
      have := (arcLen_lt_half_iff es hlo.le (by linarith [pi_pos])).mpr (not_le.mp hcon)
      linarith
    have hd := dist_le_arcLen es hge
    rw [norm_sub_rev] at hd
    have hadd := arcLen_add es (by linarith [pi_pos] : φ0 ≤ φ0 + π) hge
    linarith

theorem chains_hold (hn : 2 ≤ P.n) (hi : i < P.n) (S : SideData P e θ i side es φ0 φ) {r m : ℕ}
    (hrm : r + m ≤ P.n - 1) (hang : ∀ s, 1 ≤ s → s ≤ r + m → φ s ≤ φ0 + π) :
    AllHold (chainsR P i side r m) (chordX P e θ) := by
  have hlen : (ptsL P i side).length = P.n - 1 := by simp [ptsL]
  have hel : ∀ t (ht : t < (ptsL P i side).length), (ptsL P i side)[t] < P.n ∧
      pt e θ P.n (ptsL P i side)[t] = circlePt es (φ (t + 1)) := by
    intro t ht
    have h := S.pts t (by omega)
    rwa [List.getD_eq_getElem _ _ ht] at h
  have hpni : pt e θ P.n (P.n + i) = circlePt es (φ0 + π) := by
    rw [pt_add, ← pt_lt e θ hi, S.pti, circlePt_add_pi]
  intro row hr
  unfold chainsR at hr
  rw [List.mem_append] at hr
  rcases hr with hr | hr
  · rw [← List.take_add] at hr
    refine chainRows_hold P e θ hn es i _ φ0 (fun t => φ (t + 1)) (by omega) S.pti ?_ ?_ ?_ ?_ row hr
    · intro t ht
      rw [List.length_take] at ht
      rw [List.getElem_take]
      have := hel t (by omega)
      exact ⟨by omega, this.2⟩
    · intro s t hst ht
      rw [List.length_take] at ht
      exact S.mono _ _ (by omega) (by omega) (by omega)
    · intro t ht
      rw [List.length_take] at ht
      exact (S.lo _ (by omega) (by omega)).le
    · intro t ht
      rw [List.length_take] at ht
      exact hang _ (by omega) (by omega)
  · rw [List.mem_flatMap] at hr
    obtain ⟨al, hal, hr⟩ := hr
    obtain ⟨k, hk, hkal⟩ := List.mem_iff_getElem.mp hal
    rw [List.getElem_zipIdx] at hkal
    subst hkal
    rw [List.length_zipIdx, List.length_take] at hk
    have hkr : k < r := by omega
    simp only [zero_add, List.getElem_take] at hr
    rw [chain_list_eq _ (show k + 1 ≤ r by omega)] at hr
    set K := r - (k + 1) + m with hK
    have hKlen : (((ptsL P i side).drop (k + 1)).take K).length = K := by
      simp only [List.length_take, List.length_drop, hlen]
      omega
    have hl1 := S.lo (k + 1) (by omega) (by omega)
    refine chainRows_hold P e θ hn es _ _ (φ (k + 1))
      (fun t => if t < K then φ (k + 1 + t + 1) else φ0 + π)
      (by have := (hel k (by omega)).1; omega) (hel k (by omega)).2 ?_ ?_ ?_ ?_ row hr
    · intro t ht
      rw [List.length_append, hKlen, List.length_singleton] at ht
      by_cases htK : t < K
      · rw [List.getElem_append_left (by rw [hKlen]; exact htK), List.getElem_take, List.getElem_drop]
        have := hel (k + 1 + t) (by omega)
        simp only [htK, ↓reduceIte]
        exact ⟨by omega, this.2⟩
      · rw [List.getElem_append_right (by rw [hKlen]; omega)]
        simp only [htK, ↓reduceIte, List.getElem_singleton]
        exact ⟨by omega, hpni⟩
    · intro s t hst ht
      rw [List.length_append, hKlen, List.length_singleton] at ht
      by_cases htK : t < K
      · have hsK : s < K := by omega
        simp only [htK, hsK, ↓reduceIte]
        exact S.mono _ _ (by omega) (by omega) (by omega)
      · simp only [htK, ↓reduceIte]
        by_cases hsK : s < K
        · simp only [hsK, ↓reduceIte]
          exact hang _ (by omega) (by omega)
        · simp only [hsK, ↓reduceIte]
          exact le_rfl
    · intro t ht
      rw [List.length_append, hKlen, List.length_singleton] at ht
      by_cases htK : t < K
      · simp only [htK, ↓reduceIte]
        exact S.mono _ _ (by omega) (by omega) (by omega)
      · simp only [htK, ↓reduceIte]
        exact hang _ (by omega) (by omega)
    · intro t ht
      rw [List.length_append, hKlen, List.length_singleton] at ht
      by_cases htK : t < K
      · simp only [htK, ↓reduceIte]
        linarith [hang (k + 1 + t + 1) (by omega) (by omega)]
      · simp only [htK, ↓reduceIte]
        linarith

/-- All rows of the structure `(side, r, m)` hold, given the offsets of the side. -/
theorem rows_hold (hn : 2 ≤ P.n) (hi : i < P.n) (S : SideData P e θ i side es φ0 φ) {r m : ℕ}
    (hm : 2 ≤ m) (hrm : r + m ≤ P.n - 1)
    (h1 : 1 ≤ r → arcLen es φ0 (φ r) < bigLambda V)
    (h2 : bigLambda V < arcLen es φ0 (φ (r + 1)))
    (h3 : arcLen es φ0 (φ (r + m)) < perimeter es / 2)
    (h4 : r + m ≤ P.n - 2 → perimeter es / 2 < arcLen es φ0 (φ (r + m + 1)))
    (h5 : ∀ s, 1 ≤ s → s ≤ r + m → arcLen es φ0 (φ s) ≤ perimeter es / 2)
    (h6 : ∀ s, r + m < s → s ≤ P.n - 1 → perimeter es / 2 ≤ arcLen es φ0 (φ s)) :
    AllHold (offsR P i side r m ++ earcR P i side r m ++ chainsR P i side r m) (chordX P e θ) := by
  have hang : ∀ s, 1 ≤ s → s ≤ r + m → φ s ≤ φ0 + π := fun s h1 h2 =>
    (arcLen_le_half_iff es (S.lo s h1 (by omega)).le
      (by linarith [S.hi s h1 (by omega), pi_pos])).mp (h5 s h1 h2)
  exact allHold_append (allHold_append (offs_hold S hm hrm h1 h2 h3 h4) (earc_hold hn hi S hang h6))
    (chains_hold hn hi S hrm hang)

end rows

/-! ### The two sides of a point -/

theorem off_cw (e : V ≃ₗ[ℝ] ℂ) {n : ℕ} {θ : ℕ → ℝ} (hc : Config e n θ) {i s : ℕ} (hs : s ≤ n) :
    arcLen (e.trans conjL) (-θ i) (2 * π - θ (i + n - s)) =
      perimeter e - arcLen e (θ i) (θ (i + (n - s))) := by
  have hidx : i + n - s = i + (n - s) := by omega
  have h1 : θ i ≤ θ (i + (n - s)) := hc.mono.monotone (by omega)
  have h2 : θ (i + (n - s)) ≤ θ (i + n) := hc.mono.monotone (by omega)
  have h3 : θ (i + n) = θ i + 2 * π := hc.per i
  have h4 := arcLen_add e h1 h2
  rw [h3, arcLen_full] at h4
  rw [h3] at h2
  rw [hidx, arcLen_conj e (by linarith), neg_neg, neg_sub,
    ← arcLen_add_two_pi e (θ (i + (n - s)) - 2 * π) (θ i), sub_add_cancel]
  linarith

theorem sideData0 (P : Params) (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) (hc : Config e P.n θ) (hn : 1 ≤ P.n) {i : ℕ}
    (hi : i < P.n) : SideData P e θ i 0 e (θ i) (fun s => θ (i + s)) where
  mono s t _ hst _ := hc.mono.monotone (by omega)
  lo s hs _ := hc.mono (by omega)
  hi s _ hs := by
    have := hc.mono (show i + s < i + P.n by omega)
    rw [hc.per i] at this
    exact this
  pts t ht := by
    have hg : (ptsL P i 0).getD t 0 = (i + (t + 1)) % P.n := by
      rw [ptsL, getD_map_range _ _ ht, ite_eq_left rfl]
    rw [hg]
    exact ⟨Nat.mod_lt _ (by omega), by rw [pt_lt e θ (Nat.mod_lt _ (by omega)), circlePt_mod e hc.per]⟩
  pti := pt_lt e θ hi
  off t ht := by
    have hg : (oL P i 0).getD t Form.zero = ccw P i (t + 1) := by
      rw [oL, getD_map_range _ _ ht, ite_eq_left rfl]
    rw [hg, evalF_ccw_chordX P e θ hc hn hi]
  L := evalF_formL_chordX P e θ hc hn
  lam := evalF_formLam_chordX P e θ hc hn

theorem sideData1 (P : Params) (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) (hc : Config e P.n θ) (hn : 1 ≤ P.n) {i : ℕ}
    (hi : i < P.n) :
    SideData P e θ i 1 (e.trans conjL) (-θ i) (fun s => 2 * π - θ (i + P.n - s)) where
  mono s t _ hst ht := by
    have := hc.mono.monotone (show i + P.n - t ≤ i + P.n - s by omega)
    show 2 * π - θ (i + P.n - s) ≤ 2 * π - θ (i + P.n - t)
    linarith
  lo s hs _ := by
    have := hc.mono (show i + P.n - s < i + P.n by omega)
    rw [hc.per i] at this
    show -θ i < 2 * π - θ (i + P.n - s)
    linarith
  hi s _ hs := by
    have := hc.mono (show i < i + P.n - s by omega)
    show 2 * π - θ (i + P.n - s) < -θ i + 2 * π
    linarith
  pts t ht := by
    have hg : (ptsL P i 1).getD t 0 = (i + P.n - (t + 1)) % P.n := by
      rw [ptsL, getD_map_range _ _ ht, ite_eq_right Nat.one_ne_zero]
    rw [hg]
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    show _ = circlePt (e.trans conjL) (2 * π - θ (i + P.n - (t + 1)))
    rw [pt_lt e θ (Nat.mod_lt _ (by omega)), circlePt_mod e hc.per, circlePt_conj, neg_sub,
      ← circlePt_add_two_pi e (θ (i + P.n - (t + 1)) - 2 * π), sub_add_cancel]
  pti := by rw [pt_lt e θ hi, circlePt_conj, neg_neg]
  off t ht := by
    have hg : (oL P i 1).getD t Form.zero =
        ((formL P).add (formL P)).sub (ccw P i (P.n - (t + 1))) := by
      rw [oL, getD_map_range _ _ ht, ite_eq_right Nat.one_ne_zero]
    show _ = 10000 * arcLen (e.trans conjL) (-θ i) (2 * π - θ (i + P.n - (t + 1)))
    rw [hg, evalF_sub, evalF_add, evalF_formL_chordX P e θ hc hn, evalF_ccw_chordX P e θ hc hn hi,
      off_cw e hc (by omega)]
    ring
  L := by rw [perimeter_conj]; exact evalF_formL_chordX P e θ hc hn
  lam := evalF_formLam_chordX P e θ hc hn

end StructAux

open StructAux in
/-- For a side with at least two window points, the structure with the true `(side, r, m)` is generated and its
rows hold. -/
theorem struct_holds (P : Params) (hn : P.n = 9) (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) (hc : Config e P.n θ)
    (hnd : Nondegenerate e P.n θ) (hlam0 : bigLambda V ≤ perimeter e / 2) {i : ℕ} (hi : i < P.n)
    {side : ℕ} (hside : side < 2) (hm : 2 ≤ trueM e θ P.n i side) :
    ∃ j, ∃ hj : j < (structures P i).length,
      (structures P i)[j].side = side ∧ (structures P i)[j].r = trueR e θ P.n i side ∧
      (structures P i)[j].m = trueM e θ P.n i side ∧ AllHold (structures P i)[j].rows (chordX P e θ) := by
  have hn2 : 2 ≤ P.n := by omega
  have hn1 : 1 ≤ P.n := by omega
  suffices h : ∃ s ∈ structures P i, s.side = side ∧ s.r = trueR e θ P.n i side ∧
      s.m = trueM e θ P.n i side ∧ AllHold s.rows (chordX P e θ) by
    obtain ⟨s, hs, h1, h2, h3, h4⟩ := h
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs
    exact ⟨j, hj, h1, h2, h3, h4⟩
  rcases (by omega : side = 0 ∨ side = 1) with rfl | rfl
  · -- the counterclockwise side, window closed at `L`
    have S := sideData0 P e θ hc hn1 hi
    obtain ⟨R, M, hR, hM, hRM, ha, hb, hcin, hcout⟩ :=
      side_prefix e (n := P.n) (φ0 := θ i) (φ := fun s => θ (i + s)) S.mono
        (fun s h1 h2 => (S.lo s h1 h2).le) true
    have htR : trueR e θ P.n i 0 = R := by rw [trueR, ite_eq_left rfl]; exact hR
    have htM : trueM e θ P.n i 0 = M := by rw [trueM, ite_eq_left rfl]; exact hM
    rw [htM] at hm
    refine ⟨mkStruct P i 0 R M, mkStruct_mem P i (by omega) hm (by omega), rfl, htR.symm, htM.symm, ?_⟩
    refine rows_hold hn2 hi S hm hRM ?_ ?_ ?_ ?_ ?_ ?_
    · intro hR1
      exact lt_of_le_of_ne (ha R hR1 le_rfl) (hnd i hi R hR1 (by omega)).1
    · exact not_le.mp (hb (R + 1) (by omega) (by omega))
    · exact lt_of_le_of_ne (ite_closed (hcin (R + M) (by omega) le_rfl))
        (hnd i hi (R + M) (by omega) (by omega)).2.1
    · intro _
      exact ite_closed_not (hcout (R + M + 1) (by omega) (by omega))
    · intro s h1 h2
      by_cases hsR : s ≤ R
      · exact (ha s h1 hsR).trans hlam0
      · exact ite_closed (hcin s (by omega) h2)
    · intro s h1 h2
      exact (ite_closed_not (hcout s h1 h2)).le
  · -- the clockwise side through the reflected parametrization, window open at `L`
    have S := sideData1 P e θ hc hn1 hi
    obtain ⟨R, M, hR, hM, hRM, ha, hb, hcin, hcout⟩ :=
      side_prefix (e.trans conjL) (n := P.n) (φ0 := -θ i) (φ := fun s => 2 * π - θ (i + P.n - s)) S.mono
        (fun s h1 h2 => (S.lo s h1 h2).le) false
    have htR : trueR e θ P.n i 1 = R := by rw [trueR, ite_eq_right Nat.one_ne_zero]; exact hR
    have htM : trueM e θ P.n i 1 = M := by rw [trueM, ite_eq_right Nat.one_ne_zero]; exact hM
    rw [htM] at hm
    have hper : perimeter (e.trans conjL) = perimeter e := perimeter_conj e
    refine ⟨mkStruct P i 1 R M, mkStruct_mem P i (by omega) hm (by omega), rfl, htR.symm, htM.symm, ?_⟩
    refine rows_hold hn2 hi S hm hRM ?_ ?_ ?_ ?_ ?_ ?_
    · intro hR1
      refine lt_of_le_of_ne (ha R hR1 le_rfl) (fun heq => (hnd i hi (P.n - R) (by omega) (by omega)).2.2 ?_)
      have := off_cw e hc (i := i) (s := R) (by omega)
      linarith
    · exact not_le.mp (hb (R + 1) (by omega) (by omega))
    · exact ite_open (hcin (R + M) (by omega) le_rfl)
    · intro _
      refine lt_of_le_of_ne (ite_open_not (hcout (R + M + 1) (by omega) (by omega))) (fun heq =>
        (hnd i hi (P.n - (R + M + 1)) (by omega) (by omega)).2.1 ?_)
      have := off_cw e hc (i := i) (s := R + M + 1) (by omega)
      rw [hper] at heq
      linarith
    · intro s h1 h2
      by_cases hsR : s ≤ R
      · exact (ha s h1 hsR).trans (hper ▸ hlam0)
      · exact (ite_open (hcin s (by omega) h2)).le
    · intro s h1 h2
      exact ite_open_not (hcout s h1 h2)

end Chord

end FreezeTag
