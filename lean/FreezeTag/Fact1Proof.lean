import FreezeTag.Fact1Seq
import FreezeTag.PropGGeom

/-!
# Fact 1 in every normed plane

`fact1_of_finrank`: in a real normed space of dimension 2, if the closed unit ball lies in the
convex hull of points `q 0, ..., q m`, then the perimeter of the unit circle is at most the length
of the closed walk `q 0, q 1, ..., q m, q 0`. The supporting-edge hypothesis of `Fact1` is not used.

The proof is a discrete Crofton argument. For a linear functional `θ`, its values along a monotone
inscribed polygon of the circle do not alternate around a level (`not_alternate`, from
`exists_diag_point`), so their variation is at most twice their range; that range is at most the
range of `θ` on the points `q i`, which is at most half the variation of `θ` along the closed walk
(`sum_abs_chord_le_walk`). Norming functionals of the chords and their negatives, sorted by angle on
the unit circle of the dual plane, give functionals `Θ j` with `∑ j, |Θ j x| ≤ 4 ‖x‖` for every `x`
and `4 ‖v‖ ≤ ∑ j, |Θ j v|` for every chord `v` (`exists_crofton_family`). Summing the
one-dimensional inequalities over `j` bounds every inscribed polygon, hence the perimeter.
-/

open Real Set Finset

noncomputable section

namespace FreezeTag

namespace Fact1Proof

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- (G): the values of a linear functional at four points of the circle in counterclockwise order
within one turn do not alternate around a level. -/
theorem not_alternate (e : V ≃ₗ[ℝ] ℂ) (θ : V →L[ℝ] ℝ) {a b c d s : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hda : d ≤ a + 2 * π) (h1 : s < θ (circlePt e a)) (h2 : θ (circlePt e b) < s)
    (h3 : s < θ (circlePt e c)) (h4 : θ (circlePt e d) < s) : False := by
  obtain ⟨l, m, hl0, hl1, hm0, hm1, h⟩ := exists_diag_point e hab hbc hcd hda
  have h' := congrArg θ h
  simp only [map_add, map_smul, smul_eq_mul] at h'
  have k1 : s < (1 - l) * θ (circlePt e a) + l * θ (circlePt e c) := by
    rcases eq_or_lt_of_le hl0 with rfl | hl
    · simpa using h1
    · nlinarith [mul_pos hl (sub_pos.2 h3), mul_nonneg (sub_nonneg.2 hl1) (sub_pos.2 h1).le]
  have k2 : (1 - m) * θ (circlePt e b) + m * θ (circlePt e d) < s := by
    rcases eq_or_lt_of_le hm0 with rfl | hm
    · simpa using h2
    · nlinarith [mul_pos hm (sub_pos.2 h4), mul_nonneg (sub_nonneg.2 hm1) (sub_pos.2 h2).le]
  linarith

/-- (U): along a monotone inscribed polygon within one turn, the variation of a linear functional
is at most twice the length of any interval containing its values at the vertices. -/
theorem sum_abs_circle_le (e : V ≃ₗ[ℝ] ℂ) (θ : V →L[ℝ] ℝ) (u : ℕ → ℝ) (n : ℕ) {a₀ A B : ℝ}
    (hu : ∀ i j, i ≤ j → j ≤ n → u i ≤ u j) (hmem : ∀ k ≤ n, a₀ ≤ u k ∧ u k ≤ a₀ + 2 * π)
    (hy : ∀ k ≤ n, A ≤ θ (circlePt e (u k)) ∧ θ (circlePt e (u k)) ≤ B) :
    ∑ k ∈ range n, |θ (circlePt e (u (k + 1))) - θ (circlePt e (u k))| ≤ 2 * (B - A) := by
  have hwin : ∀ a d, a ≤ d → d ≤ n → u d ≤ u a + 2 * π := fun a d had hdn => by
    linarith [(hmem d hdn).2, (hmem a (had.trans hdn)).1]
  refine Fact1Seq.sum_abs_sub_le_of_noPattern (fun k => θ (circlePt e (u k))) n hy ?_ ?_
  · intro a b c d s hab hbc hcd hdn ha hb hc hd
    exact not_alternate e θ (hu a b hab (hbc.trans (hcd.trans hdn))) (hu b c hbc (hcd.trans hdn))
      (hu c d hcd hdn) (hwin a d (hab.trans (hbc.trans hcd)) hdn) ha hb hc hd
  · intro a b c d s hab hbc hcd hdn ha hb hc hd
    refine not_alternate e (-θ) (s := -s) (hu a b hab (hbc.trans (hcd.trans hdn)))
      (hu b c hbc (hcd.trans hdn)) (hu c d hcd hdn) (hwin a d (hab.trans (hbc.trans hcd)) hdn)
      ?_ ?_ ?_ ?_ <;> simp only [neg_apply, neg_lt_neg_iff] <;> assumption

omit [FiniteDimensional ℝ V] in
/-- A linear functional bounded above on a set is bounded above on its convex hull. -/
theorem le_of_mem_convexHull (θ : V →L[ℝ] ℝ) {S : Set V} {B : ℝ} (hS : ∀ y ∈ S, θ y ≤ B) {x : V}
    (hx : x ∈ convexHull ℝ S) : θ x ≤ B :=
  convexHull_min (t := {w | θ w ≤ B}) hS
    (convex_halfSpace_le ⟨fun x y => map_add θ x y, fun c x => map_smul θ c x⟩ B) hx

omit [FiniteDimensional ℝ V] in
/-- A linear functional bounded below on a set is bounded below on its convex hull. -/
theorem ge_of_mem_convexHull (θ : V →L[ℝ] ℝ) {S : Set V} {A : ℝ} (hS : ∀ y ∈ S, A ≤ θ y) {x : V}
    (hx : x ∈ convexHull ℝ S) : A ≤ θ x :=
  convexHull_min (t := {w | A ≤ θ w}) hS
    (convex_halfSpace_ge ⟨fun x y => map_add θ x y, fun c x => map_smul θ c x⟩ A) hx

/-- Steps (R) and (W): for a linear functional, the variation along a monotone inscribed polygon is
at most the variation along a closed walk whose convex hull contains the unit ball. -/
theorem sum_abs_chord_le_walk (e : V ≃ₗ[ℝ] ℂ) (θ : V →L[ℝ] ℝ) (Q : ℕ → V) {N : ℕ} (hN0 : 0 < N)
    (hN : Q N = Q 0) {S : Set V} (hS : ∀ y ∈ S, ∃ i < N, Q i = y)
    (hball : Metric.closedBall (0 : V) 1 ⊆ convexHull ℝ S) (u : ℕ → ℝ) (hu : Monotone u)
    (hmem : ∀ i, u i ∈ Icc 0 (2 * π)) (n : ℕ) :
    ∑ k ∈ range n, |θ (circlePt e (u (k + 1)) - circlePt e (u k))| ≤
      ∑ i ∈ range N, |θ (Q (i + 1) - Q i)| := by
  have hne : (range N).Nonempty := ⟨0, mem_range.mpr hN0⟩
  obtain ⟨p, hp, hpmax⟩ := exists_max_image (range N) (fun i => θ (Q i)) hne
  obtain ⟨p', hp', hpmin⟩ := exists_min_image (range N) (fun i => θ (Q i)) hne
  have hcirc : ∀ t, circlePt e t ∈ convexHull ℝ S := fun t =>
    hball (mem_closedBall_zero_iff.mpr (norm_circlePt e t).le)
  have hup : ∀ t, θ (circlePt e t) ≤ θ (Q p) := fun t => by
    refine le_of_mem_convexHull θ (fun y hy => ?_) (hcirc t)
    obtain ⟨i, hi, rfl⟩ := hS y hy
    exact hpmax i (mem_range.mpr hi)
  have hlow : ∀ t, θ (Q p') ≤ θ (circlePt e t) := fun t => by
    refine ge_of_mem_convexHull θ (fun y hy => ?_) (hcirc t)
    obtain ⟨i, hi, rfl⟩ := hS y hy
    exact hpmin i (mem_range.mpr hi)
  have h1 := sum_abs_circle_le e θ u n (a₀ := 0) (A := θ (Q p')) (B := θ (Q p))
    (fun i j hij _ => hu hij) (fun k _ => ⟨(hmem k).1, by linarith [(hmem k).2]⟩)
    (fun k _ => ⟨hlow _, hup _⟩)
  have h2 := Fact1Seq.two_mul_abs_sub_le_sum (fun i => θ (Q i)) (N := N) (a := p) (b := p')
    (by simp only [hN]) (mem_range.mp hp).le (mem_range.mp hp').le
  beta_reduce at h2
  simp only [map_sub]
  have h3 := le_abs_self (θ (Q p) - θ (Q p'))
  linarith

omit [FiniteDimensional ℝ V] in
/-- Step 1: the perimeter is at most any bound on the lengths of monotone inscribed polygons. -/
theorem perimeter_le_of_chords (e : V ≃ₗ[ℝ] ℂ) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ u : ℕ → ℝ, Monotone u → (∀ i, u i ∈ Icc 0 (2 * π)) → ∀ n : ℕ,
      ∑ k ∈ range n, ‖circlePt e (u (k + 1)) - circlePt e (u k)‖ ≤ L) :
    perimeter e ≤ L := by
  unfold perimeter eVariationOn
  refine ENNReal.toReal_le_of_le_ofReal hL (iSup_le fun p => ?_)
  obtain ⟨n, u, hu, hmem⟩ := p
  change ∑ i ∈ range n, edist (circlePt e (u (i + 1))) (circlePt e (u i)) ≤ _
  have hs : ∑ i ∈ range n, edist (circlePt e (u (i + 1))) (circlePt e (u i)) =
      ENNReal.ofReal (∑ i ∈ range n, ‖circlePt e (u (i + 1)) - circlePt e (u i)‖) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _)]
    exact sum_congr rfl fun i _ => by rw [edist_dist, dist_eq_norm]
  rw [hs]
  exact ENNReal.ofReal_le_ofReal (h u hu hmem n)

/-- Finitely many angles in `[0, 2π)`, sorted, followed by the first one plus `2π`. -/
theorem exists_sorted_angles (T : Finset ℝ) (hT : ∀ t ∈ T, t ∈ Ico 0 (2 * π)) (hne : T.Nonempty) :
    ∃ (M : ℕ) (α : ℕ → ℝ), (∀ i j, i ≤ j → j ≤ M → α i ≤ α j) ∧
      (∀ j ≤ M, α 0 ≤ α j ∧ α j ≤ α 0 + 2 * π) ∧ α M = α 0 + 2 * π ∧
      ∀ t ∈ T, ∃ j < M, α j = t := by
  have hM0 : 0 < T.card := card_pos.mpr hne
  obtain ⟨emb, hemb⟩ : ∃ emb : Fin T.card ↪o ℝ, emb = T.orderEmbOfFin rfl := ⟨_, rfl⟩
  have hembT : ∀ i, emb i ∈ Ico 0 (2 * π) := fun i => hT _ (by
    rw [hemb]; exact T.orderEmbOfFin_mem rfl i)
  obtain ⟨α, hα⟩ : ∃ α : ℕ → ℝ, ∀ j, α j =
      if h : j < T.card then emb ⟨j, h⟩ else emb ⟨0, hM0⟩ + 2 * π := ⟨_, fun _ => rfl⟩
  have hα0 : α 0 = emb ⟨0, hM0⟩ := by rw [hα, dite_eq_left hM0]
  have hαM : α T.card = emb ⟨0, hM0⟩ + 2 * π := by rw [hα, dite_eq_right (lt_irrefl _)]
  have hlt : ∀ j (h : j < T.card), α j = emb ⟨j, h⟩ := fun j h => by rw [hα, dite_eq_left h]
  refine ⟨T.card, α, ?_, ?_, by rw [hαM, hα0], ?_⟩
  · intro i j hij hjM
    rcases lt_or_eq_of_le hjM with hj | rfl
    · rw [hlt i (hij.trans_lt hj), hlt j hj]
      exact emb.monotone (Fin.mk_le_mk.mpr hij)
    · rcases lt_or_eq_of_le hij with hi | rfl
      · rw [hlt i hi, hαM]
        linarith [(hembT ⟨i, hi⟩).2, (hembT ⟨0, hM0⟩).1]
      · exact le_rfl
  · intro j hjM
    rcases lt_or_eq_of_le hjM with hj | rfl
    · rw [hlt j hj, hα0]
      exact ⟨emb.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j)),
        by linarith [(hembT ⟨j, hj⟩).2, (hembT ⟨0, hM0⟩).1]⟩
    · rw [hαM, hα0]
      constructor <;> linarith [pi_pos]
  · intro t ht
    have ht' : t ∈ Set.range emb := by
      rw [hemb, Finset.range_orderEmbOfFin]
      exact ht
    obtain ⟨⟨j, hj⟩, rfl⟩ := ht'
    exact ⟨j, hj, hlt j hj⟩

/-- Step (Z): norming functionals of finitely many vectors and their negatives, sorted by angle on
the unit circle of the dual plane as `ψ 0, ..., ψ M = ψ 0`, give functionals
`Θ j = ψ (j + 1) - ψ j` with `∑ j, |Θ j x| ≤ 4 ‖x‖` for every `x` and `4 ‖v k‖ ≤ ∑ j, |Θ j (v k)|`
for the given vectors. -/
theorem exists_crofton_family (hdim : Module.finrank ℝ V = 2) (v : ℕ → V) (n : ℕ) :
    ∃ (M : ℕ) (Θ : ℕ → V →L[ℝ] ℝ), (∀ x : V, ∑ j ∈ range M, |Θ j x| ≤ 4 * ‖x‖) ∧
      ∀ k < n, 4 * ‖v k‖ ≤ ∑ j ∈ range M, |Θ j (v k)| := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hdim
  have hdim' : Module.finrank ℝ (V →L[ℝ] ℝ) = 2 := by
    rw [← LinearMap.toContinuousLinearMap.finrank_eq, Module.finrank_linearMap_self, hdim]
  have e' : (V →L[ℝ] ℝ) ≃ₗ[ℝ] ℂ :=
    LinearEquiv.ofFinrankEq _ ℂ (by rw [hdim', Complex.finrank_real_complex])
  choose φ hφn hφv using fun k => exists_dual_vector' ℝ (v k)
  choose β hβ hβφ using fun k => exists_angle e' (φ k) (hφn k)
  choose β' hβ' hβ'φ using fun k => exists_angle e' (-φ k) (by rw [norm_neg]; exact hφn k)
  obtain ⟨T, hT⟩ : ∃ T : Finset ℝ, T = insert 0 ((range n).image β ∪ (range n).image β') :=
    ⟨_, rfl⟩
  have hTmem : ∀ t ∈ T, t ∈ Ico 0 (2 * π) := by
    intro t ht
    rw [hT, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_image] at ht
    rcases ht with rfl | ⟨k, -, rfl⟩ | ⟨k, -, rfl⟩
    · exact ⟨le_rfl, by positivity⟩
    · exact hβ k
    · exact hβ' k
  obtain ⟨M, α, hαmono, hαwin, hαM, hαT⟩ :=
    exists_sorted_angles T hTmem ⟨0, by rw [hT]; exact mem_insert_self _ _⟩
  have hb : ∀ (t : ℝ) (x : V), |circlePt e' t x| ≤ ‖x‖ := fun t x => by
    have h := (circlePt e' t).le_opNorm x
    rwa [Real.norm_eq_abs, norm_circlePt e' t, one_mul] at h
  refine ⟨M, fun j => circlePt e' (α (j + 1)) - circlePt e' (α j), fun x => ?_, fun k hk => ?_⟩
  · have h := sum_abs_circle_le e' (ContinuousLinearMap.apply ℝ ℝ x) α M (a₀ := α 0)
      (A := -‖x‖) (B := ‖x‖) hαmono hαwin
      (fun j _ => by rw [ContinuousLinearMap.apply_apply]; exact abs_le.mp (hb _ x))
    simp only [ContinuousLinearMap.apply_apply] at h
    simp only [sub_apply]
    linarith
  · have hk' : k ∈ range n := mem_range.mpr hk
    obtain ⟨j, hj, hjα⟩ :=
      hαT (β k) (by rw [hT]; exact mem_insert_of_mem (mem_union_left _ (mem_image_of_mem β hk')))
    obtain ⟨j', hj', hj'α⟩ :=
      hαT (β' k) (by rw [hT]; exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem β' hk')))
    have h := Fact1Seq.two_mul_abs_sub_le_sum (fun j => circlePt e' (α j) (v k)) (N := M) (a := j)
      (b := j') (by simp only [hαM, circlePt_add_two_pi]) hj.le hj'.le
    beta_reduce at h
    rw [hjα, hj'α, hβφ k, hβ'φ k, neg_apply, hφv k, RCLike.ofReal_real_eq_id, id] at h
    simp only [sub_apply]
    have h2 : |‖v k‖ - -‖v k‖| = 2 * ‖v k‖ := by
      rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (by positivity)]
    linarith

/-- The length of a monotone inscribed polygon of the circle is at most the length of a closed walk
whose convex hull contains the unit ball. -/
theorem sum_chord_le (hdim : Module.finrank ℝ V = 2) (e : V ≃ₗ[ℝ] ℂ) (Q : ℕ → V) {N : ℕ}
    (hN0 : 0 < N) (hN : Q N = Q 0) {S : Set V} (hS : ∀ y ∈ S, ∃ i < N, Q i = y)
    (hball : Metric.closedBall (0 : V) 1 ⊆ convexHull ℝ S) (u : ℕ → ℝ) (hu : Monotone u)
    (hmem : ∀ i, u i ∈ Icc 0 (2 * π)) (n : ℕ) :
    ∑ k ∈ range n, ‖circlePt e (u (k + 1)) - circlePt e (u k)‖ ≤
      ∑ i ∈ range N, ‖Q (i + 1) - Q i‖ := by
  obtain ⟨M, Θ, hup, hlow⟩ :=
    exists_crofton_family hdim (fun k => circlePt e (u (k + 1)) - circlePt e (u k)) n
  have h1 : 4 * ∑ k ∈ range n, ‖circlePt e (u (k + 1)) - circlePt e (u k)‖ ≤
      ∑ k ∈ range n, ∑ j ∈ range M, |Θ j (circlePt e (u (k + 1)) - circlePt e (u k))| := by
    rw [mul_sum]
    exact sum_le_sum fun k hk => hlow k (mem_range.mp hk)
  have h2 : ∑ k ∈ range n, ∑ j ∈ range M, |Θ j (circlePt e (u (k + 1)) - circlePt e (u k))| ≤
      ∑ i ∈ range N, ∑ j ∈ range M, |Θ j (Q (i + 1) - Q i)| := by
    rw [sum_comm (s := range n), sum_comm (s := range N)]
    exact sum_le_sum fun j _ => sum_abs_chord_le_walk e (Θ j) Q hN0 hN hS hball u hu hmem n
  have h3 : ∑ i ∈ range N, ∑ j ∈ range M, |Θ j (Q (i + 1) - Q i)| ≤
      4 * ∑ i ∈ range N, ‖Q (i + 1) - Q i‖ := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => hup _
  linarith

end Fact1Proof

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- BCGH Fact 1 in every real normed plane: if the closed unit ball lies in the convex hull of
`q 0, ..., q m`, the perimeter of the unit circle is at most the length of the closed walk through
the points `q i`. The supporting-edge hypothesis of `Fact1` is not needed. -/
theorem fact1_of_finrank (hdim : Module.finrank ℝ V = 2) : Fact1 V := by
  intro e m q hball _
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → V, ∀ k, Q k = if h : k < m + 1 then q ⟨k, h⟩ else q 0 :=
    ⟨_, fun _ => rfl⟩
  have hQi : ∀ i : Fin (m + 1), Q i = q i := fun i => by rw [hQ, dite_eq_left i.isLt]
  have hQs : ∀ i : Fin (m + 1), Q ((i : ℕ) + 1) = q (i + 1) := by
    intro i
    rw [hQ]
    split_ifs with h
    · congr 1
      ext
      rw [Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.mpr fun hi => by
        rw [hi, Fin.val_last] at h; omega)]
    · have hi : i = Fin.last m := Fin.ext (by rw [Fin.val_last]; omega)
      rw [hi, Fin.last_add_one]
  have hN : Q (m + 1) = Q 0 := by
    rw [hQ, hQ, dite_eq_right (lt_irrefl _), dite_eq_left (Nat.succ_pos m)]
    rfl
  have hsum : ∑ i, ‖q (i + 1) - q i‖ = ∑ k ∈ range (m + 1), ‖Q (k + 1) - Q k‖ := by
    refine Eq.trans ?_ (Fin.sum_univ_eq_sum_range (fun k => ‖Q (k + 1) - Q k‖) (m + 1))
    exact sum_congr rfl fun i _ => by rw [hQs i, hQi i]
  rw [hsum]
  refine Fact1Proof.perimeter_le_of_chords e (sum_nonneg fun _ _ => norm_nonneg _)
    fun u hu hmem n => ?_
  refine Fact1Proof.sum_chord_le hdim e Q (Nat.succ_pos m) hN (S := Set.range q) ?_ hball u hu
    hmem n
  rintro y ⟨i, rfl⟩
  exact ⟨i, i.isLt, hQi i⟩

end FreezeTag
