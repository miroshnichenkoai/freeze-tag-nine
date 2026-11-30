import FreezeTag.Circle

/-!
# The theorem of Gao and Lau in the plane

`jamesConst_ge_sqrt_two`: in a 2-dimensional real normed space the James constant is at least `√2`.

The intermediate value theorem on `θ ↦ ‖x + circlePt e θ‖ - ‖x - circlePt e θ‖` (values `2` at
`0` and `-2` at `π`) gives unit vectors `x, y` with `‖x + y‖ = ‖x - y‖ = a > 0`. Then
`u = a⁻¹ (x + y)` and `v = a⁻¹ (x - y)` are unit vectors with `‖u + v‖ = ‖u - v‖ = 2 / a`, so the
James constant is at least `max a (2 / a) ≥ √2`.
-/

open Real Set

set_option linter.unusedSectionVars false

noncomputable section

namespace FreezeTag

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The set in the definition of the James constant is bounded above by `2`. -/
theorem bddAbove_jamesSet :
    BddAbove {r : ℝ | ∃ x y : V, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ r = min ‖x + y‖ ‖x - y‖} := by
  refine ⟨2, ?_⟩
  rintro r ⟨x, y, hx, hy, rfl⟩
  have h1 := norm_add_le x y
  have h2 := min_le_left ‖x + y‖ ‖x - y‖
  linarith

/-- Every pair of unit vectors bounds the James constant from below. -/
theorem le_jamesConst {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    min ‖x + y‖ ‖x - y‖ ≤ jamesConst V :=
  le_csSup bddAbove_jamesSet ⟨x, y, hx, hy, rfl⟩

/-- Two unit vectors `x, y` with `‖x + y‖ = ‖x - y‖`, by the intermediate value theorem along
`circlePt e`. -/
theorem exists_unit_norm_add_eq_norm_sub (e : V ≃ₗ[ℝ] ℂ) :
    ∃ x y : V, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖x + y‖ = ‖x - y‖ := by
  obtain ⟨C, hC⟩ := lipschitz_circlePt e
  have hx : ‖circlePt e 0‖ = 1 := norm_circlePt e 0
  have h2 : ‖circlePt e 0 + circlePt e 0‖ = 2 := by
    rw [← two_smul ℝ (circlePt e 0), norm_smul, hx]
    norm_num
  have hπ : circlePt e π = -circlePt e 0 := by simpa using circlePt_add_pi e 0
  have hg : Continuous fun θ => ‖circlePt e 0 + circlePt e θ‖ - ‖circlePt e 0 - circlePt e θ‖ :=
    ((continuous_const.add hC.continuous).norm).sub ((continuous_const.sub hC.continuous).norm)
  have hmem : (0 : ℝ) ∈ Icc (‖circlePt e 0 + circlePt e π‖ - ‖circlePt e 0 - circlePt e π‖)
      (‖circlePt e 0 + circlePt e 0‖ - ‖circlePt e 0 - circlePt e 0‖) := by
    rw [hπ, add_neg_cancel, sub_neg_eq_add, sub_self, norm_zero, h2]
    norm_num
  obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc' pi_pos.le hg.continuousOn hmem
  exact ⟨circlePt e 0, circlePt e θ, hx, norm_circlePt e θ, by simp only at hθ; linarith⟩

/-- The theorem of Gao and Lau for planes: the James constant is at least `√2`. -/
theorem jamesConst_ge_sqrt_two (hdim : Module.finrank ℝ V = 2) : √2 ≤ jamesConst V := by
  let e : V ≃ₗ[ℝ] ℂ := LinearEquiv.ofFinrankEq V ℂ (by rw [hdim, Complex.finrank_real_complex])
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_unit_norm_add_eq_norm_sub e
  have ha : 0 < ‖x + y‖ := by
    refine (norm_nonneg (x + y)).lt_of_ne fun h => ?_
    have hy' : y = -x := eq_neg_of_add_eq_zero_right (norm_eq_zero.mp h.symm)
    have h2 : ‖x - y‖ = 2 := by
      rw [hy', sub_neg_eq_add, ← two_smul ℝ x, norm_smul, hx]
      norm_num
    linarith
  have hJa : ‖x + y‖ ≤ jamesConst V := by
    have := le_jamesConst hx hy
    rwa [← hxy, min_self] at this
  have hu : ‖‖x + y‖⁻¹ • (x + y)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha.ne']
  have hv : ‖‖x + y‖⁻¹ • (x - y)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, ← hxy, inv_mul_cancel₀ ha.ne']
  have h1 : ‖‖x + y‖⁻¹ • (x + y) + ‖x + y‖⁻¹ • (x - y)‖ = 2 / ‖x + y‖ := by
    rw [show ‖x + y‖⁻¹ • (x + y) + ‖x + y‖⁻¹ • (x - y) = (2 * ‖x + y‖⁻¹) • x by module,
      norm_smul, hx, Real.norm_of_nonneg (by positivity)]
    ring
  have h2 : ‖‖x + y‖⁻¹ • (x + y) - ‖x + y‖⁻¹ • (x - y)‖ = 2 / ‖x + y‖ := by
    rw [show ‖x + y‖⁻¹ • (x + y) - ‖x + y‖⁻¹ • (x - y) = (2 * ‖x + y‖⁻¹) • y by module,
      norm_smul, hy, Real.norm_of_nonneg (by positivity)]
    ring
  have hJb : 2 / ‖x + y‖ ≤ jamesConst V := by
    have := le_jamesConst hu hv
    rwa [h1, h2, min_self] at this
  have hprod : ‖x + y‖ * (2 / ‖x + y‖) ≤ jamesConst V * jamesConst V :=
    mul_le_mul hJa hJb (by positivity) (ha.le.trans hJa)
  rw [mul_div_cancel₀ _ ha.ne'] at hprod
  rw [Real.sqrt_le_left (ha.le.trans hJa)]
  nlinarith

end FreezeTag
