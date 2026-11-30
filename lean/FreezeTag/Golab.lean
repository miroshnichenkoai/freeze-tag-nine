import FreezeTag.PropGGeom

/-!
# Gołąb's theorem: the unit circle of a normed plane has length between 6 and 8

`perimeter_ge_six`: an affine-regular hexagon `x, y, y - x, -x, -y, x - y` (with `‖y - x‖ = 1`,
from the intermediate value theorem) is inscribed in the unit circle in this cyclic order, all its
sides have length 1, and the circle is not shorter than a monotone polygonal walk along it.

`perimeter_le_eight`: for an Auerbach pair `x, y` (unit vectors maximizing the determinant
`planeCross (e x) (e y)`) the unit ball lies in the parallelogram with vertices `±x ± y`, whose
edges lie on supporting lines; its perimeter is 8, and `Fact1` bounds the length of the circle by
it.
-/

open Real Set

set_option linter.unusedSectionVars false

noncomputable section

namespace FreezeTag

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-! ## The determinant `planeCross` -/

theorem planeCross_self (p : ℂ) : planeCross p p = 0 := by
  unfold planeCross
  ring

theorem planeCross_swap (p q : ℂ) : planeCross q p = -planeCross p q := by
  unfold planeCross
  ring

theorem planeCross_add_right (p q r : ℂ) :
    planeCross p (q + r) = planeCross p q + planeCross p r := by
  unfold planeCross
  simp only [Complex.add_re, Complex.add_im]
  ring

theorem planeCross_sub_right (p q r : ℂ) :
    planeCross p (q - r) = planeCross p q - planeCross p r := by
  unfold planeCross
  simp only [Complex.sub_re, Complex.sub_im]
  ring

theorem planeCross_neg_right (p q : ℂ) : planeCross p (-q) = -planeCross p q := by
  unfold planeCross
  simp only [Complex.neg_re, Complex.neg_im]
  ring

theorem planeCross_neg_left (p q : ℂ) : planeCross (-p) q = -planeCross p q := by
  unfold planeCross
  simp only [Complex.neg_re, Complex.neg_im]
  ring

theorem planeCross_smul_left (c : ℝ) (p q : ℂ) : planeCross (c • p) q = c * planeCross p q := by
  unfold planeCross
  simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem planeCross_smul_right (c : ℝ) (p q : ℂ) : planeCross p (c • q) = c * planeCross p q := by
  unfold planeCross
  simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-- Cramer's rule in `ℂ ≅ ℝ²`. -/
theorem planeCross_smul_identity (p q w : ℂ) :
    planeCross p q • w = planeCross w q • p + planeCross p w • q := by
  apply Complex.ext <;>
  · simp only [planeCross, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul]
    ring

/-- The sign of `planeCross` between two points of the circle is the sign of the sine of their
angle. -/
theorem sin_pos_of_planeCross_pos (e : V ≃ₗ[ℝ] ℂ) {s t : ℝ}
    (h : 0 < planeCross (e (circlePt e s)) (e (circlePt e t))) : 0 < Real.sin (t - s) := by
  rw [planeCross_circlePt] at h
  have hs := norm_pos_iff.mpr (dirV_ne_zero e s)
  have ht := norm_pos_iff.mpr (dirV_ne_zero e t)
  exact pos_of_mul_pos_right h (by positivity)

/-! ## The lower bound: an affine-regular hexagon -/

set_option linter.unusedVariables false in
/-- Gołąb's lower bound: the unit circle has length at least 6 in its own norm. -/
theorem perimeter_ge_six (hdim : Module.finrank ℝ V = 2) (e : V ≃ₗ[ℝ] ℂ) : 6 ≤ perimeter e := by
  obtain ⟨C, hC⟩ := lipschitz_circlePt e
  have hx : ‖circlePt e 0‖ = 1 := norm_circlePt e 0
  have hπ : circlePt e π = -circlePt e 0 := by simpa using circlePt_add_pi e 0
  have h2π : circlePt e (2 * π) = circlePt e 0 := by simpa using circlePt_add_two_pi e 0
  have hcont : Continuous fun θ => ‖circlePt e θ - circlePt e 0‖ :=
    (hC.continuous.sub continuous_const).norm
  have hmem : (1 : ℝ) ∈ Icc ‖circlePt e 0 - circlePt e 0‖ ‖circlePt e π - circlePt e 0‖ := by
    rw [sub_self, norm_zero, hπ, norm_neg_sub_self _ hx]
    norm_num
  obtain ⟨θ₁, ⟨h0, h1⟩, hθ₁⟩ := intermediate_value_Icc pi_pos.le hcont.continuousOn hmem
  simp only at hθ₁
  have hθ₁0 : 0 < θ₁ := by
    refine h0.lt_of_ne fun h => ?_
    rw [← h, sub_self, norm_zero] at hθ₁
    norm_num at hθ₁
  have hθ₁π : θ₁ < π := by
    refine h1.lt_of_ne fun h => ?_
    rw [h, hπ, norm_neg_sub_self _ hx] at hθ₁
    norm_num at hθ₁
  obtain ⟨θ₂, ⟨h20, h21⟩, hθ₂⟩ := exists_angle e (circlePt e θ₁ - circlePt e 0) hθ₁
  have hD : 0 < planeCross (e (circlePt e 0)) (e (circlePt e θ₁)) :=
    planeCross_circlePt_pos e hθ₁0 (by linarith)
  have hs2 : 0 < Real.sin θ₂ := by
    have := sin_pos_of_planeCross_pos e (s := 0) (t := θ₂)
      (by rw [hθ₂, map_sub, planeCross_sub_right, planeCross_self, sub_zero]; exact hD)
    rwa [sub_zero] at this
  have hs12 : 0 < Real.sin (θ₂ - θ₁) :=
    sin_pos_of_planeCross_pos e (by
      rw [hθ₂, map_sub, planeCross_sub_right, planeCross_self, zero_sub, planeCross_swap, neg_neg]
      exact hD)
  have hθ₂π : θ₂ ≤ π := by
    by_contra h
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := θ₂ - 2 * π) (by linarith) (by linarith)
    rw [Real.sin_sub_two_pi] at this
    linarith
  have hθ₁₂ : θ₁ ≤ θ₂ := by
    by_contra h
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := θ₂ - θ₁) (by linarith) (by linarith)
    linarith
  have hy1 : ‖circlePt e θ₁‖ = 1 := norm_circlePt e θ₁
  have c1 := dist_le_arcLen e hθ₁0.le
  have c2 := dist_le_arcLen e hθ₁₂
  have c3 := dist_le_arcLen e hθ₂π
  have c4 := dist_le_arcLen e (by linarith : π ≤ θ₁ + π)
  have c5 := dist_le_arcLen e (by linarith : θ₁ + π ≤ θ₂ + π)
  have c6 := dist_le_arcLen e (by linarith : θ₂ + π ≤ 2 * π)
  rw [hθ₁] at c1
  rw [hθ₂, sub_sub_cancel_left, norm_neg, hx] at c2
  rw [hθ₂, hπ, show -circlePt e 0 - (circlePt e θ₁ - circlePt e 0) = -circlePt e θ₁ by abel,
    norm_neg, hy1] at c3
  rw [circlePt_add_pi, hπ, neg_sub_neg, norm_sub_rev, hθ₁] at c4
  rw [circlePt_add_pi, circlePt_add_pi, hθ₂, neg_sub_neg, sub_sub_cancel, hx] at c5
  rw [circlePt_add_pi, h2π, hθ₂, sub_neg_eq_add, add_sub_cancel, hy1] at c6
  have hsum : perimeter e = arcLen e 0 θ₁ + arcLen e θ₁ θ₂ + arcLen e θ₂ π + arcLen e π (θ₁ + π) +
      arcLen e (θ₁ + π) (θ₂ + π) + arcLen e (θ₂ + π) (2 * π) := by
    rw [arcLen_add e hθ₁0.le hθ₁₂, arcLen_add e (hθ₁0.le.trans hθ₁₂) hθ₂π,
      arcLen_add e (by linarith) (by linarith : π ≤ θ₁ + π),
      arcLen_add e (by linarith) (by linarith : θ₁ + π ≤ θ₂ + π),
      arcLen_add e (by linarith) (by linarith : θ₂ + π ≤ 2 * π)]
    rfl
  linarith

/-! ## The upper bound: an Auerbach parallelogram -/

/-- Unit vectors `x, y` maximizing `planeCross (e x) (e y)` over pairs of unit vectors (an Auerbach
pair). -/
theorem exists_max_planeCross (e : V ≃ₗ[ℝ] ℂ) :
    ∃ x y : V, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      ∀ u w : V, ‖u‖ = 1 → ‖w‖ = 1 → planeCross (e u) (e w) ≤ planeCross (e x) (e y) := by
  have hcpt : IsCompact (Metric.sphere (0 : V) 1 ×ˢ Metric.sphere (0 : V) 1) :=
    (isCompact_sphere 0 1).prod (isCompact_sphere 0 1)
  have hne : (Metric.sphere (0 : V) 1 ×ˢ Metric.sphere (0 : V) 1).Nonempty :=
    ⟨(circlePt e 0, circlePt e 0), by simp [norm_circlePt]⟩
  have he : Continuous e := by simpa using LinearMap.continuous_of_finiteDimensional (e : V →ₗ[ℝ] ℂ)
  have hc : Continuous fun p : V × V => planeCross (e p.1) (e p.2) := by
    unfold planeCross
    fun_prop
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hmax⟩ := hcpt.exists_isMaxOn hne hc.continuousOn
  refine ⟨x, y, by simpa using hx, by simpa using hy, fun u w hu hw => ?_⟩
  exact hmax (show (u, w) ∈ Metric.sphere (0 : V) 1 ×ˢ Metric.sphere (0 : V) 1 by simp [hu, hw])

/-- A bound on unit vectors extends to the unit ball: first argument. -/
theorem abs_planeCross_le_left (e : V ≃ₗ[ℝ] ℂ) {y : V} {M : ℝ}
    (h : ∀ u : V, ‖u‖ = 1 → planeCross (e u) (e y) ≤ M) {z : V} (hz : ‖z‖ ≤ 1) :
    |planeCross (e z) (e y)| ≤ M := by
  obtain ⟨w, hw, c, hc0, hc1, rfl⟩ := exists_unit_smul z hz (circlePt e 0) (norm_circlePt e 0)
  have h1 := h w hw
  have h2 := h (-w) (by rw [norm_neg, hw])
  rw [map_neg, planeCross_neg_left] at h2
  have hM : |planeCross (e w) (e y)| ≤ M := abs_le.mpr ⟨by linarith, h1⟩
  rw [map_smul, planeCross_smul_left, abs_mul, abs_of_nonneg hc0]
  calc c * |planeCross (e w) (e y)| ≤ 1 * M := mul_le_mul hc1 hM (abs_nonneg _) zero_le_one
    _ = M := one_mul M

/-- A bound on unit vectors extends to the unit ball: second argument. -/
theorem abs_planeCross_le_right (e : V ≃ₗ[ℝ] ℂ) {x : V} {M : ℝ}
    (h : ∀ w : V, ‖w‖ = 1 → planeCross (e x) (e w) ≤ M) {z : V} (hz : ‖z‖ ≤ 1) :
    |planeCross (e x) (e z)| ≤ M := by
  obtain ⟨w, hw, c, hc0, hc1, rfl⟩ := exists_unit_smul z hz (circlePt e 0) (norm_circlePt e 0)
  have h1 := h w hw
  have h2 := h (-w) (by rw [norm_neg, hw])
  rw [map_neg, planeCross_neg_right] at h2
  have hM : |planeCross (e x) (e w)| ≤ M := abs_le.mpr ⟨by linarith, h1⟩
  rw [map_smul, planeCross_smul_right, abs_mul, abs_of_nonneg hc0]
  calc c * |planeCross (e x) (e w)| ≤ 1 * M := mul_le_mul hc1 hM (abs_nonneg _) zero_le_one
    _ = M := one_mul M

/-- Coordinates in the basis `x, y` (Cramer's rule). -/
theorem eq_combo_planeCross (e : V ≃ₗ[ℝ] ℂ) {x y : V} (hM : 0 < planeCross (e x) (e y)) (z : V) :
    z = (planeCross (e z) (e y) / planeCross (e x) (e y)) • x +
      (planeCross (e x) (e z) / planeCross (e x) (e y)) • y := by
  apply e.injective
  rw [map_add, map_smul, map_smul]
  exact eq_combo_of_smul hM (planeCross_smul_identity (e x) (e y) (e z))

/-- A point with coordinates in `[-1, 1]` lies in the parallelogram with vertices `±x ± y`. -/
theorem mem_convexHull_parallelogram {x y : V} {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    a • x + b • y ∈ convexHull ℝ (Set.range ![x + y, -x + y, -x - y, x - y]) := by
  rw [abs_le] at ha hb
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  set w : Fin 4 → ℝ := ![(1 + a) * (1 + b) / 4, (1 - a) * (1 + b) / 4, (1 - a) * (1 - b) / 4,
    (1 + a) * (1 - b) / 4] with hw_def
  have hw : ∀ i ∈ Finset.univ, 0 ≤ w i := by
    intro i _
    fin_cases i
    · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  have hw1 : ∑ i ∈ Finset.univ, w i = 1 := by
    rw [Fin.sum_univ_four]
    simp only [hw_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  have h := (convex_convexHull ℝ (Set.range ![x + y, -x + y, -x - y, x - y])).sum_mem hw hw1
    (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
  convert h using 1
  rw [Fin.sum_univ_four]
  simp only [hw_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  module

/-- A continuous linear functional `z ↦ s * planeCross c (e z)`. -/
theorem exists_clm_planeCross (e : V ≃ₗ[ℝ] ℂ) (s : ℝ) (c : ℂ) :
    ∃ f : V →L[ℝ] ℝ, ∀ z, f z = s * planeCross c (e z) := by
  let g : V →ₗ[ℝ] ℝ :=
    { toFun := fun z => s * planeCross c (e z)
      map_add' := fun z w => by
        simp only [map_add, planeCross_add_right]
        ring
      map_smul' := fun r z => by
        simp only [map_smul, planeCross_smul_right, RingHom.id_apply, smul_eq_mul]
        ring }
  exact ⟨LinearMap.toContinuousLinearMap g, fun z => rfl⟩

/-- An edge `q i q (i + 1)` on a supporting line `s * planeCross c (e ·) = M`. -/
theorem supporting_of (e : V ≃ₗ[ℝ] ℂ) {M : ℝ} (hM : 0 < M) (q : Fin 4 → V) (i : Fin 4) (s : ℝ)
    (c : ℂ)
    (hi : s * planeCross c (e (q i)) = M) (hi1 : s * planeCross c (e (q (i + 1))) = M)
    (hj : ∀ j, s * planeCross c (e (q j)) ≤ M) :
    ∃ f : V →L[ℝ] ℝ, f ≠ 0 ∧ f (q (i + 1)) = f (q i) ∧ ∀ j, f (q j) ≤ f (q i) := by
  obtain ⟨f, hf⟩ := exists_clm_planeCross e s c
  refine ⟨f, fun h0 => ?_, by rw [hf, hf, hi, hi1], fun j => by rw [hf, hf, hi]; exact hj j⟩
  have := hf (q i)
  rw [h0, zero_apply, hi] at this
  linarith

set_option linter.unusedVariables false in
/-- Gołąb's upper bound: the unit circle has length at most 8 in its own norm, given `Fact1`. -/
theorem perimeter_le_eight (hdim : Module.finrank ℝ V = 2) (hF : Fact1 V) (e : V ≃ₗ[ℝ] ℂ) :
    perimeter e ≤ 8 := by
  obtain ⟨x, y, hx, hy, hmax⟩ := exists_max_planeCross e
  have hM : 0 < planeCross (e x) (e y) :=
    (planeCross_circlePt_pos e (x := 0) (y := π / 2) (by positivity)
      (by linarith [pi_pos])).trans_le (hmax _ _ (norm_circlePt e 0) (norm_circlePt e (π / 2)))
  have hyx : planeCross (e y) (e x) = -planeCross (e x) (e y) := planeCross_swap _ _
  let q : Fin 4 → V := ![x + y, -x + y, -x - y, x - y]
  have hball : Metric.closedBall (0 : V) 1 ⊆ convexHull ℝ (Set.range q) := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    have hL := abs_planeCross_le_left e (fun u hu => hmax u y hu hy) hz
    have hR := abs_planeCross_le_right e (fun w hw => hmax x w hx hw) hz
    rw [eq_combo_planeCross e hM z]
    refine mem_convexHull_parallelogram ?_ ?_
    · rw [abs_div, abs_of_pos hM, div_le_one hM]
      exact hL
    · rw [abs_div, abs_of_pos hM, div_le_one hM]
      exact hR
  have hsupp : ∀ i : Fin (3 + 1), ∃ f : V →L[ℝ] ℝ,
      f ≠ 0 ∧ f (q (i + 1)) = f (q i) ∧ ∀ j, f (q j) ≤ f (q i) := by
    intro i
    fin_cases i
    · refine supporting_of e hM q 0 1 (e x) ?_ ?_ fun j => ?_
      · simp [q, planeCross_add_right, planeCross_self]
      · simp [q, planeCross_add_right, planeCross_neg_right, planeCross_self]
      · fin_cases j <;> simp [q, planeCross_add_right, planeCross_sub_right, planeCross_neg_right,
          planeCross_self] <;> linarith
    · refine supporting_of e hM q 1 1 (e y) ?_ ?_ fun j => ?_
      · simp [q, planeCross_add_right, planeCross_neg_right, planeCross_self, hyx]
      · simp [q, planeCross_sub_right, planeCross_neg_right, planeCross_self, hyx]
      · fin_cases j <;> simp [q, planeCross_add_right, planeCross_sub_right, planeCross_neg_right,
          planeCross_self, hyx] <;> linarith
    · refine supporting_of e hM q 2 (-1) (e x) ?_ ?_ fun j => ?_
      · simp [q, planeCross_sub_right, planeCross_neg_right, planeCross_self]
      · simp [q, planeCross_sub_right, planeCross_self]
      · fin_cases j <;> simp [q, planeCross_add_right, planeCross_sub_right, planeCross_neg_right,
          planeCross_self] <;> linarith
    · refine supporting_of e hM q 3 (-1) (e y) ?_ ?_ fun j => ?_
      · simp [q, planeCross_sub_right, planeCross_self, hyx]
      · simp [q, planeCross_add_right, planeCross_self, hyx]
      · fin_cases j <;> simp [q, planeCross_add_right, planeCross_sub_right, planeCross_neg_right,
          planeCross_self, hyx] <;> linarith
  have h := hF e 3 q hball hsupp
  have hsum : ∑ i : Fin (3 + 1), ‖q (i + 1) - q i‖ = 8 := by
    rw [Fin.sum_univ_four]
    change ‖q 1 - q 0‖ + ‖q 2 - q 1‖ + ‖q 3 - q 2‖ + ‖q 0 - q 3‖ = 8
    simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    rw [show -x + y - (x + y) = (-2 : ℝ) • x by module,
      show -x - y - (-x + y) = (-2 : ℝ) • y by module,
      show x - y - (-x - y) = (2 : ℝ) • x by module, show x + y - (x - y) = (2 : ℝ) • y by module,
      norm_smul, norm_smul, norm_smul, norm_smul, hx, hy]
    norm_num
  linarith

end FreezeTag
