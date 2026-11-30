import FreezeTag.ArcMain
import FreezeTag.ChordMain
import FreezeTag.ChordLimit
import FreezeTag.C9Main

/-!
# The boundary form for at most nine points

`boundary_form_le_nine_formal`: for every 2-dimensional real normed space `V` and every finite set `P` of at most
nine unit vectors, one awake robot at the origin can wake all robots at the points of `P` by time `1 + Λ(V)` (a
wake-up tree, `WTree`, that visits each point of `P` exactly once). Hypotheses: Gołąb's theorem (the unit circle
has length between 6 and 8 in its own norm), the theorem of Gao and Lau (the James constant is at least `√2`), and
BCGH Fact 1 in the polygon form `Fact1` (the unit circle is not longer than a polygon around the unit ball with
supporting edges).

Proof: `|P| ≤ 2` is direct. For `3 ≤ |P| ≤ 9` the limit argument `schedule_of_nondeg` reduces to nondegenerate
sets; there some point has both sides served (`served_of_refute`, the arc searches with `g1 ≥ 0` from
Proposition G, for `|P| ≤ 8`; `nine_of_plan` with the kernel-checked plan of `C9Main.lean` for `|P| = 9`, after
relabelling so that gap 0 is a largest gap and `g_1 ≥ g_8`), and `schedule_of_served_point` builds the
schedule.
-/

open Real Set

set_option linter.unusedSectionVars false

noncomputable section

namespace FreezeTag

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-! ## Auxiliary lemmas: configurations, schedules with distinct points, the lists of a side -/

namespace NineAux

theorem arcLen_sub_two_pi_both (e : V ≃ₗ[ℝ] ℂ) (a b : ℝ) :
    arcLen e (a - 2 * π) (b - 2 * π) = arcLen e a b := by
  rw [← arcLen_add_two_pi e (a - 2 * π) (b - 2 * π), sub_add_cancel, sub_add_cancel]

/-- Every point `circlePt e (θ j)` of a configuration is one of the points `0, ..., n - 1`. -/
theorem cfg_point_mod (e : V ≃ₗ[ℝ] ℂ) {n : ℕ} {θ : ℕ → ℝ}
    (hper : ∀ k, θ (k + n) = θ k + 2 * π) (j : ℕ) : circlePt e (θ j) = circlePt e (θ (j % n)) := by
  have key : ∀ q k, circlePt e (θ (k + n * q)) = circlePt e (θ k) := by
    intro q k
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show k + n * (q + 1) = (k + n * q) + n by ring, hper, circlePt_add_two_pi, ih]
  conv_lhs => rw [← Nat.mod_add_div j n]
  exact key _ _

/-- The points of a configuration of `Q` lie in `Q`. -/
theorem cfg_mem (e : V ≃ₗ[ℝ] ℂ) {n : ℕ} (hn : 1 ≤ n) {θ : ℕ → ℝ} (hper : ∀ k, θ (k + n) = θ k + 2 * π)
    {Q : Finset V} (hmem : ∀ p, p ∈ Q ↔ ∃ k < n, circlePt e (θ k) = p) (m : ℕ) : circlePt e (θ m) ∈ Q := by
  rw [cfg_point_mod e hper m]
  exact (hmem _).mpr ⟨m % n, Nat.mod_lt _ (by omega), rfl⟩

/-- Lemma W4 for one side, with the points of the schedule a permutation of `A ++ C`. -/
theorem exists_tree_of_sideServed_perm {lam : ℝ} {p : V} {A C : List V} (h : SideServed lam p A C) :
    ∃ T : WTree V, T.points.Perm (A ++ C) ∧ T.span p ≤ lam := by
  obtain ⟨hA, Cw, Cs, rfl, hempty, hwalk, hserve⟩ := h
  -- the server's subtree, started from `s`
  have server : ∀ s : V, ∃ S : WTree V, S.points.Perm Cs ∧
      (Cs = [] → S.span s = 0) ∧
      (Cs ≠ [] → (serverStart p A).2 + S.span (serverStart p A).1 ≤ lam) := by
    intro _
    rcases hserve with hCs | ⟨B, xk, F, hCs, hle⟩
    · exact ⟨.nil, by simp [hCs, WTree.points], fun _ => by simp [WTree.span], fun h => absurd hCs h⟩
    · refine ⟨.node xk (chain B.reverse) (chain F), ?_, ?_, ?_⟩
      · rw [hCs]
        simp only [WTree.points, points_chain]
        exact (((List.reverse_perm B).append_right F).cons xk).trans List.perm_middle.symm
      · intro h; simp [hCs] at h
      · intro _
        simp only [WTree.span, span_chain]
        linarith
  cases A with
  | nil =>
    rcases hempty rfl with hCw | hCs
    · subst hCw
      obtain ⟨S, hSpts, hS0, hSle⟩ := server p
      refine ⟨S, by simpa using hSpts, ?_⟩
      by_cases hCs : Cs = []
      · rw [hS0 hCs]; simpa [walkLen] using hA
      · simpa [serverStart] using hSle hCs
    · subst hCs
      refine ⟨chain Cw, by simp [points_chain], ?_⟩
      rw [span_chain]; simpa using hwalk
  | cons a A' =>
    obtain ⟨S, hSpts, hS0, hSle⟩ := server a
    refine ⟨.node a (chain (A' ++ Cw)) S, ?_, ?_⟩
    · simp only [WTree.points, points_chain, List.cons_append, List.append_assoc]
      exact ((hSpts.append_left Cw).append_left A').cons a
    · simp only [WTree.span, span_chain]
      simp only [List.cons_append, walkLen] at hwalk
      apply add_le_of_le_sub_left
      apply max_le
      · linarith
      · by_cases hCs : Cs = []
        · rw [hS0 hCs]; linarith [walkLen_nonneg a (A' ++ Cw)]
        · have := hSle hCs; simp only [serverStart] at this; linarith

/-- Lemma W4 with the points of the schedule a permutation of `p`, the two sides and their windows. -/
theorem exists_tree_of_served_perm {lam : ℝ} {p : V} (hp : ‖p‖ = 1) {A C A' C' : List V}
    (h : SideServed lam p A C) (h' : SideServed lam p A' C') :
    ∃ T : WTree V, T.points.Perm (p :: (A ++ C ++ (A' ++ C'))) ∧ T.span 0 ≤ 1 + lam := by
  obtain ⟨T1, h1pts, h1le⟩ := exists_tree_of_sideServed_perm h
  obtain ⟨T2, h2pts, h2le⟩ := exists_tree_of_sideServed_perm h'
  refine ⟨.node p T1 T2, (h1pts.append h2pts).cons p, ?_⟩
  simp only [WTree.span, sub_zero, hp]
  linarith [max_le h1le h2le]

/-! ## The lists of a side -/

theorem mem_map_filter_succ {α : Type*} {m : ℕ} {q : ℕ → Bool} {f : ℕ → α} {x : α} :
    x ∈ (((List.range m).map (· + 1)).filter q).map f ↔ ∃ s, 1 ≤ s ∧ s ≤ m ∧ q s = true ∧ f s = x := by
  simp only [List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨s, ⟨⟨s', hs', rfl⟩, hq⟩, rfl⟩
    exact ⟨s' + 1, by omega, by omega, hq, rfl⟩
  · rintro ⟨s, h1, h2, hq, rfl⟩
    exact ⟨s, ⟨⟨s - 1, by omega, by omega⟩, hq⟩, rfl⟩

theorem nodup_map_filter_succ {α : Type*} (m : ℕ) (q : ℕ → Bool) (f : ℕ → α)
    (hinj : ∀ s t, 1 ≤ s → s ≤ m → 1 ≤ t → t ≤ m → f s = f t → s = t) :
    ((((List.range m).map (· + 1)).filter q).map f).Nodup := by
  refine List.Nodup.map_on ?_ ((List.nodup_range.map (add_left_injective 1)).filter q)
  intro x hx y hy hxy
  simp only [List.mem_filter, List.mem_map, List.mem_range] at hx hy
  obtain ⟨⟨x', hx', rfl⟩, -⟩ := hx
  obtain ⟨⟨y', hy', rfl⟩, -⟩ := hy
  exact hinj _ _ (by omega) (by omega) (by omega) (by omega) hxy

theorem mem_sideA_iff {e : V ≃ₗ[ℝ] ℂ} {φ0 : ℝ} {φ : ℕ → ℝ} {n : ℕ} {x : V} :
    x ∈ sideA e φ0 φ n ↔
      ∃ s, 1 ≤ s ∧ s ≤ n - 1 ∧ arcLen e φ0 (φ s) ≤ bigLambda V ∧ circlePt e (φ s) = x := by
  unfold sideA
  rw [mem_map_filter_succ]
  simp only [decide_eq_true_eq]

theorem mem_sideC_iff {e : V ≃ₗ[ℝ] ℂ} {φ0 : ℝ} {φ : ℕ → ℝ} {n : ℕ} {closed : Bool} {x : V} :
    x ∈ sideC e φ0 φ n closed ↔
      ∃ s, 1 ≤ s ∧ s ≤ n - 1 ∧ (bigLambda V < arcLen e φ0 (φ s) ∧
        (if closed then arcLen e φ0 (φ s) ≤ perimeter e / 2 else arcLen e φ0 (φ s) < perimeter e / 2)) ∧
        circlePt e (φ s) = x := by
  unfold sideC
  rw [mem_map_filter_succ]
  simp only [decide_eq_true_eq]

theorem nodup_sideA {e : V ≃ₗ[ℝ] ℂ} {φ0 : ℝ} {φ : ℕ → ℝ} {n : ℕ}
    (hinj : ∀ s t, 1 ≤ s → s ≤ n - 1 → 1 ≤ t → t ≤ n - 1 → circlePt e (φ s) = circlePt e (φ t) → s = t) :
    (sideA e φ0 φ n).Nodup := by
  unfold sideA
  exact nodup_map_filter_succ _ _ _ hinj

theorem nodup_sideC {e : V ≃ₗ[ℝ] ℂ} {φ0 : ℝ} {φ : ℕ → ℝ} {n : ℕ} {closed : Bool}
    (hinj : ∀ s t, 1 ≤ s → s ≤ n - 1 → 1 ≤ t → t ≤ n - 1 → circlePt e (φ s) = circlePt e (φ t) → s = t) :
    (sideC e φ0 φ n closed).Nodup := by
  unfold sideC
  exact nodup_map_filter_succ _ _ _ hinj

/-- A point of the clockwise side is a point of the configuration. -/
theorem circlePt_cw_eq (e : V ≃ₗ[ℝ] ℂ) {n : ℕ} (θ : ℕ → ℝ) (i : ℕ) {s : ℕ} (hs : s ≤ n) :
    circlePt (e.trans conjL) (2 * π - θ (i + n - s)) = circlePt e (θ (i + (n - s))) := by
  rw [circlePt_conj, show i + n - s = i + (n - s) by omega, neg_sub,
    ← circlePt_add_two_pi e (θ (i + (n - s)) - 2 * π), sub_add_cancel]

/-- The clockwise offset of a point is the perimeter minus its counterclockwise offset. -/
theorem arcLen_cw_eq (e : V ≃ₗ[ℝ] ℂ) {n : ℕ} {θ : ℕ → ℝ} (hθ : StrictMono θ)
    (hper : ∀ k, θ (k + n) = θ k + 2 * π) (i : ℕ) {s : ℕ} (hs : s ≤ n) :
    arcLen (e.trans conjL) (-θ i) (2 * π - θ (i + n - s)) =
      perimeter e - arcLen e (θ i) (θ (i + (n - s))) := by
  have h1 : θ i ≤ θ (i + (n - s)) := hθ.monotone (by omega)
  have h2 : θ (i + (n - s)) ≤ θ i + 2 * π := by rw [← hper]; exact hθ.monotone (by omega)
  rw [show i + n - s = i + (n - s) by omega,
    arcLen_conj e (a := -θ i) (b := 2 * π - θ (i + (n - s))) (by linarith), neg_neg, neg_sub,
    ← arcLen_add_two_pi e (θ (i + (n - s)) - 2 * π) (θ i), sub_add_cancel, ← arcLen_full e (θ i),
    ← arcLen_add e h1 h2]
  ring

theorem tags_append {α : Type*} {g : ℕ → α} {n : ℕ} {P1 P2 : ℕ → Prop} {l1 l2 : List α}
    (h1 : ∀ x ∈ l1, ∃ t < n, P1 t ∧ g t = x) (h2 : ∀ x ∈ l2, ∃ t < n, P2 t ∧ g t = x) :
    ∀ x ∈ l1 ++ l2, ∃ t < n, (P1 t ∨ P2 t) ∧ g t = x := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨t, ht, hp, rfl⟩ := h1 x h
    exact ⟨t, ht, Or.inl hp, rfl⟩
  · obtain ⟨t, ht, hp, rfl⟩ := h2 x h
    exact ⟨t, ht, Or.inr hp, rfl⟩

theorem nodup_append_of_tags {α : Type*} {g : ℕ → α} {n : ℕ}
    (hinj : ∀ s t, s < n → t < n → g s = g t → s = t)
    {P1 P2 : ℕ → Prop} {l1 l2 : List α} (hd1 : l1.Nodup) (hd2 : l2.Nodup)
    (h1 : ∀ x ∈ l1, ∃ t < n, P1 t ∧ g t = x) (h2 : ∀ x ∈ l2, ∃ t < n, P2 t ∧ g t = x)
    (hdis : ∀ t < n, P1 t → P2 t → False) : (l1 ++ l2).Nodup := by
  rw [List.nodup_append]
  refine ⟨hd1, hd2, ?_⟩
  intro a ha b hb hab
  obtain ⟨s, hs, hp1, rfl⟩ := h1 a ha
  obtain ⟨t, ht, hp2, rfl⟩ := h2 b hb
  obtain rfl := hinj s t hs ht hab
  exact hdis s hs hp1 hp2

/-- The point `i`, its two sides and their windows are distinct points: side 0 lies at counterclockwise offset
below `L` (the offset `L` is excluded by nondegeneracy), side 1 at offset at least `L`. -/
theorem nodup_sides (e : V ≃ₗ[ℝ] ℂ) {n : ℕ} {θ : ℕ → ℝ} (hθ : StrictMono θ)
    (hper : ∀ k, θ (k + n) = θ k + 2 * π) {i : ℕ} (hi : i < n)
    (hL : ∀ s, 1 ≤ s → s ≤ n - 1 → arcLen e (θ i) (θ (i + s)) ≠ perimeter e / 2) :
    (circlePt e (θ i) :: (sideA e (θ i) (fun s => θ (i + s)) n ++ sideC e (θ i) (fun s => θ (i + s)) n true ++
      (sideA (e.trans conjL) (-θ i) (fun s => 2 * π - θ (i + n - s)) n ++
        sideC (e.trans conjL) (-θ i) (fun s => 2 * π - θ (i + n - s)) n false))).Nodup := by
  have hΛL : bigLambda V ≤ perimeter e / 2 := bigLambda_le_half_perimeter e
  have hinj : ∀ s t, s < n → t < n → circlePt e (θ (i + s)) = circlePt e (θ (i + t)) → s = t := by
    intro s t hs ht hst
    have hs' : θ (i + s) ∈ Ico (θ i) (θ i + 2 * π) :=
      ⟨hθ.monotone (by omega), by rw [← hper]; exact hθ (by omega)⟩
    have ht' : θ (i + t) ∈ Ico (θ i) (θ i + 2 * π) :=
      ⟨hθ.monotone (by omega), by rw [← hper]; exact hθ (by omega)⟩
    have := hθ.injective (circlePt_injOn e (θ i) hs' ht' hst)
    omega
  have hinj1 : ∀ s t, 1 ≤ s → s ≤ n - 1 → 1 ≤ t → t ≤ n - 1 →
      circlePt (e.trans conjL) (2 * π - θ (i + n - s)) = circlePt (e.trans conjL) (2 * π - θ (i + n - t)) →
        s = t := by
    intro s t h1 h2 h3 h4 h
    rw [circlePt_cw_eq e θ i (by omega : s ≤ n), circlePt_cw_eq e θ i (by omega : t ≤ n)] at h
    have := hinj (n - s) (n - t) (by omega) (by omega) h
    omega
  have hA0 : ∀ x ∈ sideA e (θ i) (fun s => θ (i + s)) n, ∃ t < n,
      (1 ≤ t ∧ arcLen e (θ i) (θ (i + t)) ≤ bigLambda V) ∧ circlePt e (θ (i + t)) = x := by
    intro x hx
    obtain ⟨s, h1, h2, h3, h4⟩ := mem_sideA_iff.mp hx
    exact ⟨s, by omega, ⟨h1, h3⟩, h4⟩
  have hC0 : ∀ x ∈ sideC e (θ i) (fun s => θ (i + s)) n true, ∃ t < n,
      (1 ≤ t ∧ bigLambda V < arcLen e (θ i) (θ (i + t)) ∧ arcLen e (θ i) (θ (i + t)) ≤ perimeter e / 2) ∧
        circlePt e (θ (i + t)) = x := by
    intro x hx
    obtain ⟨s, h1, h2, ⟨h3, h3'⟩, h4⟩ := mem_sideC_iff.mp hx
    exact ⟨s, by omega, ⟨h1, h3, by simpa using h3'⟩, h4⟩
  have hA1 : ∀ x ∈ sideA (e.trans conjL) (-θ i) (fun s => 2 * π - θ (i + n - s)) n, ∃ t < n,
      (1 ≤ t ∧ perimeter e - arcLen e (θ i) (θ (i + t)) ≤ bigLambda V) ∧ circlePt e (θ (i + t)) = x := by
    intro x hx
    obtain ⟨s, h1, h2, h3, h4⟩ := mem_sideA_iff.mp hx
    rw [arcLen_cw_eq e hθ hper i (by omega : s ≤ n)] at h3
    rw [circlePt_cw_eq e θ i (by omega : s ≤ n)] at h4
    exact ⟨n - s, by omega, ⟨by omega, h3⟩, h4⟩
  have hC1 : ∀ x ∈ sideC (e.trans conjL) (-θ i) (fun s => 2 * π - θ (i + n - s)) n false, ∃ t < n,
      (1 ≤ t ∧ bigLambda V < perimeter e - arcLen e (θ i) (θ (i + t)) ∧
        perimeter e - arcLen e (θ i) (θ (i + t)) < perimeter e / 2) ∧ circlePt e (θ (i + t)) = x := by
    intro x hx
    obtain ⟨s, h1, h2, ⟨h3, h3'⟩, h4⟩ := mem_sideC_iff.mp hx
    simp only [Bool.false_eq_true, ↓reduceIte, perimeter_conj] at h3'
    rw [arcLen_cw_eq e hθ hper i (by omega : s ≤ n)] at h3 h3'
    rw [circlePt_cw_eq e θ i (by omega : s ≤ n)] at h4
    exact ⟨n - s, by omega, ⟨by omega, h3, h3'⟩, h4⟩
  have hd0 := nodup_append_of_tags hinj (nodup_sideA (fun s t _ hs _ ht h => hinj s t (by omega) (by omega) h))
    (nodup_sideC (fun s t _ hs _ ht h => hinj s t (by omega) (by omega) h)) hA0 hC0
    (fun t _ h1 h2 => by linarith [h1.2, h2.2.1])
  have hd1 := nodup_append_of_tags hinj (nodup_sideA hinj1) (nodup_sideC hinj1) hA1 hC1
    (fun t _ h1 h2 => by linarith [h1.2, h2.2.1])
  have hd01 := nodup_append_of_tags hinj hd0 hd1 (tags_append hA0 hC0) (tags_append hA1 hC1) (by
    rintro t ht (⟨h1, a⟩ | ⟨h1, a, b⟩) (⟨-, c⟩ | ⟨-, c, d⟩) <;>
    · rcases lt_or_gt_of_ne (hL t h1 (by omega)) with h | h <;> linarith)
  refine List.nodup_cons.mpr ⟨fun hmem => ?_, hd01⟩
  obtain ⟨t, ht, hP, heq⟩ := tags_append (tags_append hA0 hC0) (tags_append hA1 hC1) _ hmem
  have h0 : circlePt e (θ (i + t)) = circlePt e (θ (i + 0)) := by rw [heq, add_zero]
  obtain rfl := hinj t 0 ht (by omega) h0
  rcases hP with (⟨h, -⟩ | ⟨h, -⟩) | (⟨h, -⟩ | ⟨h, -⟩) <;> omega

/-- A point with both sides served gives a schedule of the configuration that wakes each point once. -/
theorem schedule_of_served_point (e : V ≃ₗ[ℝ] ℂ) {n : ℕ} (hn : 1 ≤ n) {θ : ℕ → ℝ} (hθ : StrictMono θ)
    (hper : ∀ k, θ (k + n) = θ k + 2 * π) {Q : Finset V}
    (hmem : ∀ p, p ∈ Q ↔ ∃ k < n, circlePt e (θ k) = p)
    (hL : ∀ i < n, ∀ s, 1 ≤ s → s ≤ n - 1 → arcLen e (θ i) (θ (i + s)) ≠ perimeter e / 2)
    {i : ℕ} (hi : i < n)
    (h0 : SideServed (bigLambda V) (circlePt e (θ i)) (Chord.sideAof e θ n i 0) (Chord.sideCof e θ n i 0))
    (h1 : SideServed (bigLambda V) (circlePt e (θ i)) (Chord.sideAof e θ n i 1) (Chord.sideCof e θ n i 1)) :
    ∃ T : WTree V, (∀ p, p ∈ T.points ↔ p ∈ Q) ∧ T.points.Nodup ∧ T.span 0 ≤ 1 + bigLambda V := by
  have h0' : SideServed (bigLambda V) (circlePt e (θ i)) (sideA e (θ i) (fun s => θ (i + s)) n)
      (sideC e (θ i) (fun s => θ (i + s)) n true) := h0
  have h1' : SideServed (bigLambda V) (circlePt e (θ i))
      (sideA (e.trans conjL) (-θ i) (fun s => 2 * π - θ (i + n - s)) n)
      (sideC (e.trans conjL) (-θ i) (fun s => 2 * π - θ (i + n - s)) n false) := h1
  obtain ⟨T, hT, hspan⟩ := exists_tree_of_served_perm (norm_circlePt e (θ i)) h0' h1'
  refine ⟨T, fun q => ?_, hT.nodup_iff.mpr (nodup_sides e hθ hper hi (hL i hi)), hspan⟩
  have hcfg := cfg_mem e hn hper hmem
  rw [hT.mem_iff]
  simp only [List.mem_cons, List.mem_append]
  constructor
  · rintro (rfl | ((h | h) | (h | h)))
    · exact hcfg i
    · obtain ⟨s, -, -, -, rfl⟩ := mem_sideA_iff.mp h
      exact hcfg (i + s)
    · obtain ⟨s, -, -, -, rfl⟩ := mem_sideC_iff.mp h
      exact hcfg (i + s)
    · obtain ⟨s, -, hs, -, rfl⟩ := mem_sideA_iff.mp h
      rw [circlePt_cw_eq e θ i (by omega : s ≤ n)]
      exact hcfg _
    · obtain ⟨s, -, hs, -, rfl⟩ := mem_sideC_iff.mp h
      rw [circlePt_cw_eq e θ i (by omega : s ≤ n)]
      exact hcfg _
  · intro hq
    obtain ⟨k, hk, rfl⟩ := (hmem _).mp hq
    by_cases hki : k = i
    · subst hki
      exact Or.inl rfl
    · right
      have hs := mem_sides e hn hθ hper hi hk hki (bigLambda_le_half_perimeter e)
      simp only at hs
      rcases hs with h | h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)

end NineAux

open NineAux in
/-- A configuration of `P` with gap 0 a largest gap and `g_8 ≤ g_1` (reflect the parametrization if needed). -/
theorem exists_config_refl (hdim : Module.finrank ℝ V = 2) (P : Finset V) (hP : ∀ p ∈ P, ‖p‖ = 1)
    {n : ℕ} (hn : P.card = n) (hn9 : n = 9) :
    ∃ (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ), StrictMono θ ∧ (∀ k, θ (k + n) = θ k + 2 * π) ∧
      (∀ p, p ∈ P ↔ ∃ k < n, circlePt e (θ k) = p) ∧
      (∀ k < n, arcLen e (θ k) (θ (k + 1)) ≤ arcLen e (θ 0) (θ 1)) ∧
      arcLen e (θ 8) (θ 9) ≤ arcLen e (θ 1) (θ 2) := by
  subst hn9
  obtain ⟨e, θ, hθ, hper, hmem, hmax⟩ := exists_config hdim P hP hn (by norm_num)
  by_cases h81 : arcLen e (θ 8) (θ 9) ≤ arcLen e (θ 1) (θ 2)
  · exact ⟨e, θ, hθ, hper, hmem, hmax, h81⟩
  push Not at h81
  -- the reflected angles: `θ' k = -θ (1 - k)`, shifted by a multiple of `2π`
  obtain ⟨θ', hθ'⟩ : ∃ θ' : ℕ → ℝ, ∀ k, θ' k = 2 * π * (((k / 9 : ℕ) : ℝ) + 1) - θ (10 - k % 9) :=
    ⟨_, fun k => rfl⟩
  have h10 : θ 10 = θ 1 + 2 * π := hper 1
  have hper' : ∀ k, θ' (k + 9) = θ' k + 2 * π := by
    intro k
    rw [hθ', hθ', show (k + 9) / 9 = k / 9 + 1 by omega, show (k + 9) % 9 = k % 9 by omega]
    push_cast
    ring
  have hmono' : StrictMono θ' := by
    apply strictMono_nat_of_lt_succ
    intro k
    rw [hθ', hθ']
    rcases (by omega : k % 9 < 8 ∨ k % 9 = 8) with h | h
    · rw [show (k + 1) / 9 = k / 9 by omega, show (k + 1) % 9 = k % 9 + 1 by omega]
      have := hθ (show 10 - (k % 9 + 1) < 10 - k % 9 by omega)
      linarith
    · rw [show (k + 1) / 9 = k / 9 + 1 by omega, show (k + 1) % 9 = 0 by omega, h,
        show (10 : ℕ) - 0 = 10 from rfl, show (10 : ℕ) - 8 = 2 from rfl, h10]
      have := hθ (show 1 < 2 by norm_num)
      push_cast
      linarith
  have hsmall : ∀ k < 9, θ' k = 2 * π - θ (10 - k) := by
    intro k hk
    rw [hθ', Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]
    push_cast
    ring
  have hpt' : ∀ k < 9, circlePt (e.trans conjL) (θ' k) = circlePt e (θ (10 - k)) := by
    intro k hk
    rw [circlePt_conj, hsmall k hk, ← circlePt_add_two_pi e (-(2 * π - θ (10 - k)))]
    congr 1
    ring
  have hmem' : ∀ p, p ∈ P ↔ ∃ k < 9, circlePt (e.trans conjL) (θ' k) = p := by
    intro p
    rw [hmem]
    constructor
    · rintro ⟨k0, hk0, rfl⟩
      refine ⟨(10 - k0) % 9, Nat.mod_lt _ (by norm_num), ?_⟩
      rw [hpt' _ (Nat.mod_lt _ (by norm_num)), cfg_point_mod e hper (10 - (10 - k0) % 9),
        cfg_point_mod e hper k0]
      congr 2
      omega
    · rintro ⟨k, hk, rfl⟩
      rw [hpt' k hk, cfg_point_mod e hper (10 - k)]
      exact ⟨(10 - k) % 9, Nat.mod_lt _ (by norm_num), rfl⟩
  -- the gaps of the reflected configuration: `g'_k = g_(9 - k)`
  have hgap' : ∀ k < 9, arcLen (e.trans conjL) (θ' k) (θ' (k + 1)) =
      arcLen e (θ (9 - k)) (θ (9 - k + 1)) := by
    intro k hk
    rw [arcLen_conj e (hmono'.monotone (Nat.le_succ k))]
    rcases (by omega : k < 8 ∨ k = 8) with h | h
    · rw [hsmall k hk, hsmall (k + 1) (by omega), show 10 - (k + 1) = 9 - k by omega,
        show 10 - k = 9 - k + 1 by omega, neg_sub, neg_sub, arcLen_sub_two_pi_both]
    · subst h
      have h9 : θ' (8 + 1) = 2 * π - θ 1 := by
        rw [hper' 0, hsmall 0 (by norm_num), show (10 : ℕ) - 0 = 10 from rfl, h10]
        ring
      rw [h9, hsmall 8 (by norm_num), neg_sub, neg_sub, arcLen_sub_two_pi_both]
  have hg0 : arcLen e (θ (9 - 0)) (θ (9 - 0 + 1)) = arcLen e (θ 0) (θ 1) := gap_add_period e hper 0
  refine ⟨e.trans conjL, θ', hmono', hper', hmem', ?_, ?_⟩
  · intro k hk
    rw [hgap' k hk, hgap' 0 (by norm_num), hg0]
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      exact hg0.le
    · exact hmax (9 - k) (by omega)
  · have a : arcLen (e.trans conjL) (θ' 8) (θ' 9) = arcLen e (θ 1) (θ 2) := hgap' 8 (by norm_num)
    have b : arcLen (e.trans conjL) (θ' 1) (θ' 2) = arcLen e (θ 8) (θ 9) := hgap' 1 (by norm_num)
    rw [a, b]
    exact h81.le

/-- Nine nondegenerate points: a schedule within `1 + Λ` that wakes each point once. -/
theorem nine_nondeg_schedule (hdim : Module.finrank ℝ V = 2)
    (hGolab : ∀ e : V ≃ₗ[ℝ] ℂ, 6 ≤ perimeter e ∧ perimeter e ≤ 8)
    (hJames : √2 ≤ jamesConst V) (hF : Fact1 V)
    (Q : Finset V) (hQ : ∀ q ∈ Q, ‖q‖ = 1) (hcard : Q.card = 9) (hnd : NondegSet Q) :
    ∃ T : WTree V, (∀ p, p ∈ T.points ↔ p ∈ Q) ∧ T.points.Nodup ∧ T.span 0 ≤ 1 + bigLambda V := by
  obtain ⟨e, θ, hθ, hper, hmem, hmax, hrefl⟩ := exists_config_refl hdim Q hQ hcard rfl
  have hcfg := NineAux.cfg_mem e (by norm_num) hper hmem
  have hnd' : Chord.Nondegenerate e 9 θ := fun i hi s hs1 hs2 =>
    hnd e (θ i) (θ (i + s)) (hθ (by omega)) (by rw [← hper]; exact hθ (by omega)) (hcfg i) (hcfg (i + s))
  obtain ⟨i, hi, h0, h1⟩ := Chord.nine_of_plan hdim hGolab hJames hF Chord.T9.E9All Chord.T9.hint9
    Chord.T9.E9All_ok Chord.T9.E9_cover e θ ⟨hθ, hper⟩ hnd' hmax hrefl
  exact NineAux.schedule_of_served_point e (by norm_num) hθ hper hmem
    (fun i hi s hs1 hs2 => (hnd' i hi s hs1 hs2).2.1) hi h0 h1

/-- At most two points: wake them one after the other. -/
theorem le_two_nodup (hdim : Module.finrank ℝ V = 2) (P : Finset V) (hP : ∀ p ∈ P, ‖p‖ = 1)
    (hcard : P.card ≤ 2) :
    ∃ T : WTree V, (∀ p, p ∈ T.points ↔ p ∈ P) ∧ T.points.Nodup ∧ T.span 0 ≤ 1 + bigLambda V := by
  classical
  have hΛ2 : 2 ≤ bigLambda V := two_le_bigLambda hdim
  obtain h | h | h : P.card = 0 ∨ P.card = 1 ∨ P.card = 2 := by omega
  · rw [Finset.card_eq_zero] at h
    subst h
    refine ⟨.nil, fun p => by simp [WTree.points], by simp [WTree.points], ?_⟩
    show (0 : ℝ) ≤ 1 + bigLambda V
    linarith
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
    have ha : ‖a‖ = 1 := hP a (Finset.mem_singleton_self a)
    refine ⟨.node a .nil .nil, fun p => by simp [WTree.points], by simp [WTree.points], ?_⟩
    show ‖a - 0‖ + max (0 : ℝ) 0 ≤ 1 + bigLambda V
    rw [sub_zero, ha, max_self]
    linarith
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h
    have ha : ‖a‖ = 1 := hP a (by simp)
    have hb : ‖b‖ = 1 := hP b (by simp)
    refine ⟨.node a (.node b .nil .nil) .nil, fun p => by simp [WTree.points], by simp [WTree.points, hab], ?_⟩
    show ‖a - 0‖ + max (‖b - a‖ + max (0 : ℝ) 0) 0 ≤ 1 + bigLambda V
    rw [sub_zero, ha, max_self, add_zero, max_eq_left (norm_nonneg _)]
    linarith [norm_sub_le b a]

/-- A nondegenerate set of `3 ≤ n ≤ 8` points: a schedule within `1 + Λ` that wakes each point once, given the
refutation of the arc search with parameters `Pa`. -/
theorem nondeg_schedule_of_refute (Pa : Arc.Params) (hn3 : 3 ≤ Pa.n) (hgl : Pa.g1Low = 0)
    (hbh : Pa.betaHigh = 40000) (hll : Pa.lamLow = 28284) (hlh : Pa.lamHigh = 40000)
    (href : ∀ x : ℕ → ℝ, Lin.InBox (Arc.ub Pa) x → Lin.AllHold (Arc.base Pa) x →
      (∀ j < Pa.n, ∃ o ∈ Arc.badSides Pa j, Lin.AllHold o x) → False)
    (hdim : Module.finrank ℝ V = 2)
    (hGolab : ∀ e : V ≃ₗ[ℝ] ℂ, 6 ≤ perimeter e ∧ perimeter e ≤ 8)
    (hJames : √2 ≤ jamesConst V)
    (hg1 : ∀ e : V ≃ₗ[ℝ] ℂ, 2 + (perimeter e / 2 - bigLambda V) ≤ bigLambda V)
    (Q : Finset V) (hQ : ∀ q ∈ Q, ‖q‖ = 1) (hcard : Q.card = Pa.n) (hnd : NondegSet Q) :
    ∃ T : WTree V, (∀ p, p ∈ T.points ↔ p ∈ Q) ∧ T.points.Nodup ∧ T.span 0 ≤ 1 + bigLambda V := by
  obtain ⟨e, θ, hθ, hper, hmem, hmax⟩ := exists_config hdim Q hQ hcard (by omega)
  have hcfg := NineAux.cfg_mem e (by omega) hper hmem
  have hnd' : Chord.Nondegenerate e Pa.n θ := fun i hi s hs1 hs2 =>
    hnd e (θ i) (θ (i + s)) (hθ (by omega)) (by rw [← hper]; exact hθ (by omega)) (hcfg i) (hcfg (i + s))
  obtain ⟨i, hi, h0, h1⟩ := served_of_refute Pa hn3 hgl hbh hll hlh href hdim hGolab hJames hg1 e θ hθ hper hmax
  exact NineAux.schedule_of_served_point e (by omega) hθ hper hmem
    (fun i hi s hs1 hs2 => (hnd' i hi s hs1 hs2).2.1) hi h0 h1

/-- The boundary form for at most nine points: a schedule within `1 + Λ` that wakes each point of `P` exactly
once. -/
theorem boundary_form_le_nine_formal (hdim : Module.finrank ℝ V = 2)
    (hGolab : ∀ e : V ≃ₗ[ℝ] ℂ, 6 ≤ perimeter e ∧ perimeter e ≤ 8)
    (hJames : √2 ≤ jamesConst V) (hF : Fact1 V)
    (P : Finset V) (hP : ∀ p ∈ P, ‖p‖ = 1) (hcard : P.card ≤ 9) :
    ∃ T : WTree V, (∀ p, p ∈ T.points ↔ p ∈ P) ∧ T.points.Nodup ∧ T.span 0 ≤ 1 + bigLambda V := by
  have hg1 : ∀ e : V ≃ₗ[ℝ] ℂ, 2 + (perimeter e / 2 - bigLambda V) ≤ bigLambda V := fun e => by
    have := propG hdim hF hJames e 0 (Or.inl rfl)
    linarith
  obtain h | h | h | h | h | h | h | h : P.card ≤ 2 ∨ P.card = 3 ∨ P.card = 4 ∨ P.card = 5 ∨ P.card = 6 ∨
      P.card = 7 ∨ P.card = 8 ∨ P.card = 9 := by omega
  · exact le_two_nodup hdim P hP h
  · exact schedule_of_nondeg hdim 3 (fun Q hQ hc hnd => nondeg_schedule_of_refute Arc.Arc3P (by decide) rfl rfl
      rfl rfl Arc.Arc3_refute hdim hGolab hJames hg1 Q hQ hc hnd) P hP h
  · exact schedule_of_nondeg hdim 4 (fun Q hQ hc hnd => nondeg_schedule_of_refute Arc.Arc4P (by decide) rfl rfl
      rfl rfl Arc.Arc4_refute hdim hGolab hJames hg1 Q hQ hc hnd) P hP h
  · exact schedule_of_nondeg hdim 5 (fun Q hQ hc hnd => nondeg_schedule_of_refute Arc.Arc5P (by decide) rfl rfl
      rfl rfl Arc.Arc5_refute hdim hGolab hJames hg1 Q hQ hc hnd) P hP h
  · exact schedule_of_nondeg hdim 6 (fun Q hQ hc hnd => nondeg_schedule_of_refute Arc.Arc6P (by decide) rfl rfl
      rfl rfl Arc.Arc6_refute hdim hGolab hJames hg1 Q hQ hc hnd) P hP h
  · exact schedule_of_nondeg hdim 7 (fun Q hQ hc hnd => nondeg_schedule_of_refute Arc.Arc7P (by decide) rfl rfl
      rfl rfl Arc.Arc7_refute hdim hGolab hJames hg1 Q hQ hc hnd) P hP h
  · exact schedule_of_nondeg hdim 8 (fun Q hQ hc hnd => nondeg_schedule_of_refute Arc.Arc8P (by decide) rfl rfl
      rfl rfl Arc.Arc8_refute hdim hGolab hJames hg1 Q hQ hc hnd) P hP h
  · exact schedule_of_nondeg hdim 9 (fun Q hQ hc hnd => nine_nondeg_schedule hdim hGolab hJames hF Q hQ hc hnd)
      P hP h

end FreezeTag
