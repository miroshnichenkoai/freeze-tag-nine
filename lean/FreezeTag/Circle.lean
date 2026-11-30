import FreezeTag.Defs

/-!
# The unit circle of a normed plane: parametrization, arc length, Facts H, M, Mon, Lemma FM

Everything is stated for the parametrization `circlePt e` given by a linear equivalence `e : V ≃ₗ[ℝ] ℂ`.
Angles `θ` are real numbers; the counterclockwise order of points of the circle is the order of their angles in a
window of length `2π`. `arcLen e a b` is the length (in the norm of `V`) of the arc from angle `a` to angle `b`.

Notation in the proofs of `proofs/disk_strategy.md`: `2L = perimeter e`, Fact H is `arcLen_half`, Fact M is
`dist_le_arcLen` and `sum_dist_le_arcLen`, Fact Mon is `norm_sub_mono`, Lemma FM is `flat_midpoint`, and (R4) of
the nine-point section is `quadrilateral`.
-/

open Real Set Metric

set_option linter.unusedSectionVars false

noncomputable section

namespace FreezeTag

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The direction of angle `θ` in `V`, not normalized. -/
def dirV (e : V ≃ₗ[ℝ] ℂ) (θ : ℝ) : V := e.symm (Complex.exp (θ * Complex.I))

/-- The length of the arc of the unit circle from angle `a` to angle `b` (`a ≤ b`). -/
def arcLen (e : V ≃ₗ[ℝ] ℂ) (a b : ℝ) : ℝ := (eVariationOn (circlePt e) (Icc a b)).toReal

variable (e : V ≃ₗ[ℝ] ℂ)

theorem dirV_ne_zero (θ : ℝ) : dirV e θ ≠ 0 := by
  unfold dirV
  rw [Ne, LinearEquiv.map_eq_zero_iff]
  exact Complex.exp_ne_zero _

theorem circlePt_eq (θ : ℝ) : circlePt e θ = ‖dirV e θ‖⁻¹ • dirV e θ := rfl

theorem norm_circlePt (θ : ℝ) : ‖circlePt e θ‖ = 1 := by
  rw [circlePt_eq, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (dirV_ne_zero e θ))]

theorem dirV_add_two_pi (θ : ℝ) : dirV e (θ + 2 * π) = dirV e θ := by
  unfold dirV
  congr 1
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem dirV_add_pi (θ : ℝ) : dirV e (θ + π) = -dirV e θ := by
  unfold dirV
  rw [← map_neg]
  congr 1
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

theorem circlePt_add_two_pi (θ : ℝ) : circlePt e (θ + 2 * π) = circlePt e θ := by
  rw [circlePt_eq, circlePt_eq, dirV_add_two_pi]

theorem circlePt_add_pi (θ : ℝ) : circlePt e (θ + π) = -circlePt e θ := by
  rw [circlePt_eq, circlePt_eq, dirV_add_pi, norm_neg, smul_neg]

/-- A positive multiple of a unit vector in direction `θ` is `circlePt e θ`. -/
theorem circlePt_of_dirV_eq {θ c : ℝ} {x : V} (hx : ‖x‖ = 1) (hc : 0 < c) (h : dirV e θ = c • x) :
    circlePt e θ = x := by
  rw [circlePt_eq, h, norm_smul, hx, Real.norm_of_nonneg hc.le, mul_one, smul_smul,
    inv_mul_cancel₀ hc.ne', one_smul]

/-- Every point of the unit sphere has an angle in `[0, 2π)`. -/
theorem exists_angle (x : V) (hx : ‖x‖ = 1) : ∃ θ ∈ Ico 0 (2 * π), circlePt e θ = x := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hex : e x ≠ 0 := by rwa [Ne, LinearEquiv.map_eq_zero_iff]
  set z := e x with hz_def
  have hz : 0 < ‖z‖ := norm_pos_iff.mpr hex
  have key : ∀ θ : ℝ, Complex.exp (θ * Complex.I) = Complex.exp ((Complex.arg z : ℝ) * Complex.I) →
      circlePt e θ = x := by
    intro θ hθ
    apply circlePt_of_dirV_eq e hx (inv_pos.mpr hz)
    unfold dirV
    rw [hθ]
    have h1 := Complex.norm_mul_exp_arg_mul_I z
    have : Complex.exp ((Complex.arg z : ℝ) * Complex.I) = (‖z‖⁻¹ : ℝ) • z := by
      rw [Complex.real_smul, Complex.ofReal_inv, eq_comm,
        inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast hz.ne'), h1]
    rw [this, map_smul, hz_def, LinearEquiv.symm_apply_apply]
  rcases le_or_gt 0 (Complex.arg z) with h | h
  · exact ⟨Complex.arg z, ⟨h, by linarith [Complex.arg_le_pi z, pi_pos]⟩, key _ rfl⟩
  · refine ⟨Complex.arg z + 2 * π, ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩, key _ ?_⟩
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The parametrization is injective on every window of length `2π`. -/
theorem circlePt_injOn (a : ℝ) : InjOn (circlePt e) (Ico a (a + 2 * π)) := by
  intro s hs t ht hst
  have hds := norm_pos_iff.mpr (dirV_ne_zero e s)
  have hdt := norm_pos_iff.mpr (dirV_ne_zero e t)
  have h1 : dirV e s = (‖dirV e s‖ / ‖dirV e t‖) • dirV e t := by
    have := congrArg (fun v => ‖dirV e s‖ • v) hst
    simp only [circlePt_eq, smul_smul] at this
    rw [mul_inv_cancel₀ hds.ne', one_smul] at this
    rw [div_eq_mul_inv]; exact this
  set c := ‖dirV e s‖ / ‖dirV e t‖ with hc_def
  have h2 : Complex.exp (s * Complex.I) = (c : ℂ) * Complex.exp (t * Complex.I) := by
    have := congrArg e h1
    unfold dirV at this
    rw [map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at this
    rw [this, Complex.real_smul]
  have hc : c = 1 := by
    have := congrArg norm h2
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_of_nonneg (div_pos hds hdt).le, mul_one] at this
    exact this.symm
  rw [hc, Complex.ofReal_one, one_mul, Complex.exp_eq_exp_iff_exists_int] at h2
  obtain ⟨n, hn⟩ := h2
  have hn' : s = t + n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa using this
  have h3 : (n : ℝ) * (2 * π) < 1 * (2 * π) := by linarith [hs.1, hs.2, ht.1, ht.2]
  have h4 : (-1 : ℝ) * (2 * π) < n * (2 * π) := by linarith [hs.1, hs.2, ht.1, ht.2]
  have h5 : (n : ℝ) < 1 := lt_of_mul_lt_mul_right h3 (by positivity)
  have h6 : (-1 : ℝ) < n := lt_of_mul_lt_mul_right h4 (by positivity)
  have h7 : n = 0 := by
    have : n < 1 := by exact_mod_cast h5
    have : -1 < n := by exact_mod_cast h6
    omega
  rw [hn', h7]
  simp

theorem dirV_eq_cos_sin (θ : ℝ) :
    dirV e θ = Real.cos θ • e.symm 1 + Real.sin θ • e.symm Complex.I := by
  unfold dirV
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  rw [Complex.exp_mul_I]
  simp [Complex.real_smul, Complex.ofReal_cos, Complex.ofReal_sin]

theorem norm_dirV_sub_le (s t : ℝ) :
    ‖dirV e s - dirV e t‖ ≤ (‖e.symm 1‖ + ‖e.symm Complex.I‖) * |s - t| := by
  rw [dirV_eq_cos_sin, dirV_eq_cos_sin]
  have h : (Real.cos s • e.symm 1 + Real.sin s • e.symm Complex.I) -
      (Real.cos t • e.symm 1 + Real.sin t • e.symm Complex.I) =
      (Real.cos s - Real.cos t) • e.symm 1 + (Real.sin s - Real.sin t) • e.symm Complex.I := by
    simp only [sub_smul]; abel
  rw [h]
  calc _ ≤ ‖(Real.cos s - Real.cos t) • e.symm 1‖ +
          ‖(Real.sin s - Real.sin t) • e.symm Complex.I‖ := norm_add_le _ _
    _ = |Real.cos s - Real.cos t| * ‖e.symm 1‖ +
          |Real.sin s - Real.sin t| * ‖e.symm Complex.I‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |s - t| * ‖e.symm 1‖ + |s - t| * ‖e.symm Complex.I‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (abs_cos_sub_cos_le s t) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (abs_sin_sub_sin_le s t) (norm_nonneg _))
    _ = _ := by ring

theorem exists_norm_dirV_ge : ∃ m > 0, ∀ θ, m ≤ ‖dirV e θ‖ := by
  let f : V →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (e : V →ₗ[ℝ] ℂ)
  have hb : ∀ θ, 1 ≤ ‖f‖ * ‖dirV e θ‖ := by
    intro θ
    have := f.le_opNorm (dirV e θ)
    have h2 : f (dirV e θ) = Complex.exp (θ * Complex.I) := by
      simp [f, dirV]
    rw [h2, Complex.norm_exp_ofReal_mul_I] at this
    exact this
  have hf : 0 < ‖f‖ := by
    rcases (norm_nonneg f).lt_or_eq with h | h
    · exact h
    · have := hb 0; rw [← h, zero_mul] at this; linarith
  refine ⟨‖f‖⁻¹, inv_pos.mpr hf, fun θ => ?_⟩
  rw [inv_eq_one_div, div_le_iff₀ hf, mul_comm]
  exact hb θ

theorem norm_normalize_sub_le {x y : V} {m : ℝ} (hm : 0 < m) (hx : m ≤ ‖x‖) (hy : m ≤ ‖y‖) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 / m * ‖x - y‖ := by
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le hm hx
  have hy0 : 0 < ‖y‖ := lt_of_lt_of_le hm hy
  have hcoef : ‖x‖⁻¹ * ‖y‖⁻¹ * (‖y‖ - ‖x‖) = ‖x‖⁻¹ - ‖y‖⁻¹ := by
    field_simp
  have h : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = ‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ * ‖y‖⁻¹ * (‖y‖ - ‖x‖)) • y := by
    rw [hcoef, smul_sub, sub_smul]; abel
  rw [h]
  have hn : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y
  calc _ ≤ ‖‖x‖⁻¹ • (x - y)‖ + ‖(‖x‖⁻¹ * ‖y‖⁻¹ * (‖y‖ - ‖x‖)) • y‖ := norm_add_le _ _
    _ = ‖x‖⁻¹ * ‖x - y‖ + ‖x‖⁻¹ * |‖y‖ - ‖x‖| := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hx0), abs_of_pos (inv_pos.mpr hy0)]
        field_simp
    _ ≤ ‖x‖⁻¹ * ‖x - y‖ + ‖x‖⁻¹ * ‖x - y‖ := by gcongr
    _ = 2 * ‖x‖⁻¹ * ‖x - y‖ := by ring
    _ ≤ 2 * m⁻¹ * ‖x - y‖ := by gcongr
    _ = 2 / m * ‖x - y‖ := by ring

theorem lipschitz_circlePt : ∃ C : NNReal, LipschitzWith C (circlePt e) := by
  obtain ⟨m, hm, hmθ⟩ := exists_norm_dirV_ge e
  set K := ‖e.symm 1‖ + ‖e.symm Complex.I‖
  have hK : 0 ≤ K := by positivity
  refine ⟨Real.toNNReal (2 / m * K), LipschitzWith.of_dist_le_mul fun s t => ?_⟩
  rw [dist_eq_norm, dist_eq_norm, circlePt_eq, circlePt_eq, Real.coe_toNNReal _ (by positivity)]
  calc _ ≤ 2 / m * ‖dirV e s - dirV e t‖ := norm_normalize_sub_le hm (hmθ s) (hmθ t)
    _ ≤ 2 / m * (K * |s - t|) := by gcongr; exact norm_dirV_sub_le e s t
    _ = 2 / m * K * ‖s - t‖ := by rw [Real.norm_eq_abs]; ring

theorem eVariationOn_ne_top (a b : ℝ) : eVariationOn (circlePt e) (Icc a b) ≠ ⊤ := by
  obtain ⟨C, hC⟩ := lipschitz_circlePt e
  have := (hC.lipschitzOnWith (s := univ)).comp_eVariationOn_le (g := id) (s := Icc a b)
    (mapsTo_univ _ _)
  rw [eVariationOn_id_Icc, Function.comp_id] at this
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) this

theorem arcLen_nonneg (a b : ℝ) : 0 ≤ arcLen e a b := ENNReal.toReal_nonneg

theorem arcLen_self (a : ℝ) : arcLen e a a = 0 := by
  unfold arcLen
  rw [eVariationOn.subsingleton _ (Set.subsingleton_Icc_of_ge le_rfl), ENNReal.toReal_zero]

theorem arcLen_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) : arcLen e a b + arcLen e b c = arcLen e a c := by
  unfold arcLen
  have h := eVariationOn.Icc_add_Icc (circlePt e) (s := univ) hab hbc (mem_univ b)
  simp only [univ_inter] at h
  rw [← h, ENNReal.toReal_add (eVariationOn_ne_top e a b) (eVariationOn_ne_top e b c)]

/-- Arc length is invariant under a shift of angles by any period of `circlePt e`. -/
theorem arcLen_add_period {c : ℝ} (hc : ∀ θ, circlePt e (θ + c) = circlePt e θ) (a b : ℝ) :
    arcLen e (a + c) (b + c) = arcLen e a b := by
  unfold arcLen
  have h := eVariationOn.comp_eq_of_monotoneOn (circlePt e) (fun θ => θ + c) (t := Icc a b)
    ((monotone_id.add_const c).monotoneOn _)
  rw [image_add_const_Icc] at h
  have hf : circlePt e ∘ (fun θ => θ + c) = circlePt e := funext hc
  rw [hf] at h
  rw [← h]

theorem arcLen_add_two_pi (a b : ℝ) : arcLen e (a + 2 * π) (b + 2 * π) = arcLen e a b :=
  arcLen_add_period e (circlePt_add_two_pi e) a b

theorem arcLen_add_pi (a b : ℝ) : arcLen e (a + π) (b + π) = arcLen e a b := by
  unfold arcLen
  have h := eVariationOn.comp_eq_of_monotoneOn (circlePt e) (fun θ => θ + π) (t := Icc a b)
    ((monotone_id.add_const π).monotoneOn _)
  rw [image_add_const_Icc] at h
  have hf : circlePt e ∘ (fun θ => θ + π) = fun θ => -circlePt e θ := funext (circlePt_add_pi e)
  rw [hf] at h
  rw [← h]
  congr 1
  simp only [eVariationOn, edist_neg_neg]

theorem arcLen_full (a : ℝ) : arcLen e a (a + 2 * π) = perimeter e := by
  have hper : ∀ k : ℤ, ∀ θ, circlePt e (θ + k * (2 * π)) = circlePt e θ := fun k =>
    Function.Periodic.int_mul (circlePt_add_two_pi e) k
  have hpi : 0 < 2 * π := by positivity
  set k := ⌊a / (2 * π)⌋
  set r := a - k * (2 * π)
  have hk1 : (k : ℝ) ≤ a / (2 * π) := Int.floor_le _
  have hk2 : a / (2 * π) < k + 1 := Int.lt_floor_add_one _
  have hr0 : 0 ≤ r := by
    have := (le_div_iff₀ hpi).mp hk1
    simp only [r]; linarith
  have hr1 : r ≤ 2 * π := by
    have := (div_lt_iff₀ hpi).mp hk2
    simp only [r]; nlinarith
  have h1 : arcLen e a (a + 2 * π) = arcLen e r (r + 2 * π) := by
    rw [← arcLen_add_period e (hper k) r (r + 2 * π)]
    congr 1 <;> simp only [r] <;> ring
  rw [h1, ← arcLen_add e hr1 (by linarith : 2 * π ≤ r + 2 * π)]
  have h2 : arcLen e (2 * π) (r + 2 * π) = arcLen e 0 r := by
    rw [← arcLen_add_two_pi e 0 r, zero_add]
  rw [h2, add_comm, arcLen_add e hr0 hr1]
  rfl

/-- Fact H: each half of the circle has length `L = perimeter / 2`. -/
theorem arcLen_half (a : ℝ) : arcLen e a (a + π) = perimeter e / 2 := by
  have h1 := arcLen_add e (a := a) (b := a + π) (c := a + 2 * π) (by linarith [pi_pos])
    (by linarith [pi_pos])
  have h2 := arcLen_add_pi e a (a + π)
  rw [show a + π + π = a + 2 * π by ring] at h2
  rw [arcLen_full] at h1
  linarith

/-- Fact M for one chord. -/
theorem dist_le_arcLen {a b : ℝ} (hab : a ≤ b) : ‖circlePt e b - circlePt e a‖ ≤ arcLen e a b := by
  unfold arcLen
  have h := eVariationOn.edist_le (circlePt e) (s := Icc a b) (x := b) (y := a) ⟨hab, le_rfl⟩
    ⟨le_rfl, hab⟩
  rw [← dist_eq_norm]
  rw [edist_dist] at h
  exact (ENNReal.ofReal_le_iff_le_toReal (eVariationOn_ne_top e a b)).mp h

/-- Fact M: a monotone polygonal walk along the arc is not longer than the arc. -/
theorem sum_dist_le_arcLen {a b : ℝ} (t : ℕ → ℝ) (ht : Monotone t) (hmem : ∀ i, t i ∈ Icc a b) (m : ℕ) :
    ∑ i ∈ Finset.range m, ‖circlePt e (t (i + 1)) - circlePt e (t i)‖ ≤ arcLen e a b := by
  have h := eVariationOn.sum_le (f := circlePt e) (n := m) ht hmem
  have hs : ∑ i ∈ Finset.range m, ‖circlePt e (t (i + 1)) - circlePt e (t i)‖ =
      (∑ i ∈ Finset.range m, edist (circlePt e (t (i + 1))) (circlePt e (t i))).toReal := by
    rw [ENNReal.toReal_sum (fun i _ => edist_ne_top _ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg, dist_eq_norm]
  rw [hs]
  exact ENNReal.toReal_mono (eVariationOn_ne_top e a b) h

theorem arcLen_pos {a b : ℝ} (hab : a < b) (hb : b < a + 2 * π) : 0 < arcLen e a b := by
  have hne : circlePt e b ≠ circlePt e a := by
    intro h
    have := circlePt_injOn e a ⟨hab.le, hb⟩ ⟨le_rfl, by linarith [pi_pos]⟩ h
    linarith
  exact lt_of_lt_of_le (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (dist_le_arcLen e hab.le)

theorem arcLen_mono {a s t : ℝ} (has : a ≤ s) (hst : s ≤ t) : arcLen e a s ≤ arcLen e a t := by
  rw [← arcLen_add e has hst]
  linarith [arcLen_nonneg e s t]

theorem arcLen_lt_arcLen {a s t : ℝ} (has : a ≤ s) (hst : s < t) (ht : t < s + 2 * π) :
    arcLen e a s < arcLen e a t := by
  rw [← arcLen_add e has hst.le]
  linarith [arcLen_pos e hst ht]

/-- Arcs shorter than a half are exactly those of angle less than `π`. -/
theorem arcLen_lt_half_iff {a t : ℝ} (hat : a ≤ t) (ht : t < a + 3 * π) :
    arcLen e a t < perimeter e / 2 ↔ t < a + π := by
  rw [← arcLen_half e a]
  constructor
  · intro h
    by_contra hc
    exact absurd (arcLen_mono e (by linarith [pi_pos]) (not_lt.mp hc)) (not_le.mpr h)
  · intro h
    exact arcLen_lt_arcLen e hat h (by linarith [pi_pos])

theorem arcLen_le_half_iff {a t : ℝ} (hat : a ≤ t) (ht : t < a + 3 * π) :
    arcLen e a t ≤ perimeter e / 2 ↔ t ≤ a + π := by
  rw [← arcLen_half e a]
  constructor
  · intro h
    by_contra hc
    exact absurd (arcLen_lt_arcLen e (by linarith [pi_pos]) (not_le.mp hc) (by linarith))
      (not_lt.mpr h)
  · intro h
    exact arcLen_mono e (by linarith [pi_pos]) h


/-! ## Cones, Fact Mon and Lemma FM -/

theorem dirV_eq_smul (θ : ℝ) : dirV e θ = ‖dirV e θ‖ • circlePt e θ := by
  rw [circlePt_eq, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (dirV_ne_zero e θ)), one_smul]

/-- `sin (z - x) e^{iy} = sin (z - y) e^{ix} + sin (y - x) e^{iz}`, pulled back to `V`. -/
theorem sin_smul_dirV (x y z : ℝ) :
    Real.sin (z - x) • dirV e y = Real.sin (z - y) • dirV e x + Real.sin (y - x) • dirV e z := by
  rw [dirV_eq_cos_sin, dirV_eq_cos_sin, dirV_eq_cos_sin]
  have h1 : Real.sin (z - x) * Real.cos y =
      Real.sin (z - y) * Real.cos x + Real.sin (y - x) * Real.cos z := by
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
  have h2 : Real.sin (z - x) * Real.sin y =
      Real.sin (z - y) * Real.sin x + Real.sin (y - x) * Real.sin z := by
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
  simp only [smul_add, smul_smul, h1, h2, add_smul]
  abel

theorem eq_combo_of_smul {p q r : V} {β a c : ℝ} (hβ : 0 < β) (h : β • p = a • q + c • r) :
    p = (a / β) • q + (c / β) • r := by
  calc p = β⁻¹ • (β • p) := by rw [smul_smul, inv_mul_cancel₀ hβ.ne', one_smul]
    _ = _ := by rw [h, smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]

/-- Cone lemma: inside a half-turn, the point of an intermediate angle is a nonnegative
combination of the endpoints. -/
theorem circlePt_cone {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) (hz : z < x + π) :
    ∃ α γ : ℝ, 0 ≤ α ∧ 0 ≤ γ ∧ circlePt e y = α • circlePt e x + γ • circlePt e z := by
  rcases eq_or_lt_of_le (hxy.trans hyz) with hxz | hxz
  · have hy : y = x := le_antisymm (hxz ▸ hyz) hxy
    exact ⟨1, 0, zero_le_one, le_rfl, by rw [hy]; simp⟩
  · have hs : 0 < Real.sin (z - x) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h1 : 0 ≤ Real.sin (z - y) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have h2 : 0 ≤ Real.sin (y - x) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hny := norm_pos_iff.mpr (dirV_ne_zero e y)
    have hid := sin_smul_dirV e x y z
    rw [dirV_eq_smul e x, dirV_eq_smul e y, dirV_eq_smul e z, smul_smul, smul_smul,
      smul_smul] at hid
    have := eq_combo_of_smul (mul_pos hs hny) hid
    exact ⟨_, _, div_nonneg (mul_nonneg h1 (norm_nonneg _)) (mul_pos hs hny).le,
      div_nonneg (mul_nonneg h2 (norm_nonneg _)) (mul_pos hs hny).le, this⟩

theorem one_le_of_combo {p q r : V} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) {α γ : ℝ}
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (h : q = α • p + γ • r) : 1 ≤ α + γ := by
  have := norm_add_le (α • p) (γ • r)
  rw [← h, hq, norm_smul, norm_smul, hp, hr, Real.norm_of_nonneg hα, Real.norm_of_nonneg hγ] at this
  linarith

/-- Fact Mon in a cone: for unit vectors, `y = α q + γ z` with `α, γ ≥ 0` gives
`‖y - q‖ ≤ ‖z - q‖`. -/
theorem norm_sub_le_of_combo {q z y : V} (hq : ‖q‖ = 1) (hz : ‖z‖ = 1) (hy : ‖y‖ = 1) {α γ : ℝ}
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (h : y = α • q + γ • z) : ‖y - q‖ ≤ ‖z - q‖ := by
  have hσ := one_le_of_combo hq hy hz hα hγ h
  have e1 : (α + γ) • (y - q) = (α + γ - 1) • y + γ • (z - q) := by rw [h]; module
  have e2 : (α + γ) • z = α • (z - q) + y := by rw [h]; module
  have n1 : (α + γ) * ‖y - q‖ ≤ (α + γ - 1) + γ * ‖z - q‖ := by
    have := norm_add_le ((α + γ - 1) • y) (γ • (z - q))
    rw [← e1, norm_smul, norm_smul, norm_smul, hy, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg hγ, Real.norm_of_nonneg (by linarith)] at this
    linarith
  have n2 : α + γ ≤ α * ‖z - q‖ + 1 := by
    have := norm_add_le (α • (z - q)) y
    rw [← e2, norm_smul, norm_smul, hz, hy, Real.norm_of_nonneg hα,
      Real.norm_of_nonneg (by linarith)] at this
    linarith
  have key : (α + γ) * ‖y - q‖ ≤ (α + γ) * ‖z - q‖ := by linarith
  exact le_of_mul_le_mul_left key (by linarith)

theorem norm_neg_sub_self (x : V) (hx : ‖x‖ = 1) : ‖-x - x‖ = 2 := by
  have : -x - x = (-2 : ℝ) • x := by module
  rw [this, norm_smul, hx]; norm_num

/-- Fact Mon: along a half from `a`, the distance to the point of angle `a` does not decrease. -/
theorem norm_sub_mono {a s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (hta : t ≤ a + π) :
    ‖circlePt e s - circlePt e a‖ ≤ ‖circlePt e t - circlePt e a‖ := by
  rcases eq_or_lt_of_le hta with h | h
  · rw [h, circlePt_add_pi, norm_neg_sub_self _ (norm_circlePt e a)]
    calc _ ≤ ‖circlePt e s‖ + ‖circlePt e a‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_circlePt, norm_circlePt]; norm_num
  · obtain ⟨α, γ, hα, hγ, hy⟩ := circlePt_cone e has hst h
    exact norm_sub_le_of_combo (norm_circlePt e a) (norm_circlePt e t) (norm_circlePt e s) hα hγ hy

/-- Lemma FM in a cone. -/
theorem fm_of_combo {u q r : V} (hu : ‖u‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) {α γ : ℝ}
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (h : q = α • u + γ • r) :
    ‖q - u‖ + ‖r - q‖ - ‖r - u‖ ≤ 2 * (2 - ‖u + r‖) := by
  have hσ := one_le_of_combo hu hq hr hα hγ h
  have e1 : (α + γ) • (q - u) = (α + γ - 1) • q + γ • (r - u) := by rw [h]; module
  have e2 : (α + γ) • (r - q) = (α + γ - 1) • (-q) + α • (r - u) := by rw [h]; module
  have n1 : (α + γ) * ‖q - u‖ ≤ (α + γ - 1) + γ * ‖r - u‖ := by
    have := norm_add_le ((α + γ - 1) • q) (γ • (r - u))
    rw [← e1, norm_smul, norm_smul, norm_smul, hq, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg hγ, Real.norm_of_nonneg (by linarith)] at this
    linarith
  have n2 : (α + γ) * ‖r - q‖ ≤ (α + γ - 1) + α * ‖r - u‖ := by
    have := norm_add_le ((α + γ - 1) • (-q)) (α • (r - u))
    rw [← e2, norm_smul, norm_smul, norm_smul, norm_neg, hq, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg hα, Real.norm_of_nonneg (by linarith)] at this
    linarith
  have hur : ‖u + r‖ ≤ 2 := by
    have := norm_add_le u r
    rw [hu, hr] at this; linarith
  have n3 : (α + γ) * ‖u + r‖ ≤ α + γ + 1 := by
    rcases le_total γ α with hle | hle
    · have e3 : α • (u + r) = q + (α - γ) • r := by rw [h]; module
      have : α * ‖u + r‖ ≤ 1 + (α - γ) := by
        have := norm_add_le q ((α - γ) • r)
        rw [← e3, norm_smul, norm_smul, hq, hr, Real.norm_of_nonneg hα,
          Real.norm_of_nonneg (by linarith)] at this
        linarith
      have : γ * ‖u + r‖ ≤ γ * 2 := mul_le_mul_of_nonneg_left hur hγ
      linarith
    · have e3 : γ • (u + r) = q + (γ - α) • u := by rw [h]; module
      have : γ * ‖u + r‖ ≤ 1 + (γ - α) := by
        have := norm_add_le q ((γ - α) • u)
        rw [← e3, norm_smul, norm_smul, hq, hu, Real.norm_of_nonneg hγ,
          Real.norm_of_nonneg (by linarith)] at this
        linarith
      have : α * ‖u + r‖ ≤ α * 2 := mul_le_mul_of_nonneg_left hur hα
      linarith
  have key : (α + γ) * (‖q - u‖ + ‖r - q‖ - ‖r - u‖) ≤ (α + γ) * (2 * (2 - ‖u + r‖)) := by
    linarith
  exact le_of_mul_le_mul_left key (by linarith)

/-- Lemma FM (flat midpoint). -/
theorem flat_midpoint {a s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (hta : t ≤ a + π) :
    ‖circlePt e s - circlePt e a‖ + ‖circlePt e t - circlePt e s‖ - ‖circlePt e t - circlePt e a‖ ≤
      2 * (2 - ‖circlePt e a + circlePt e t‖) := by
  rcases eq_or_lt_of_le hta with h | h
  · rw [h, circlePt_add_pi, norm_neg_sub_self _ (norm_circlePt e a), add_neg_cancel, norm_zero]
    have h1 := norm_sub_le (circlePt e s) (circlePt e a)
    have h2 := norm_sub_le (-circlePt e a) (circlePt e s)
    rw [norm_circlePt, norm_circlePt] at h1
    rw [norm_neg, norm_circlePt, norm_circlePt] at h2
    linarith
  · obtain ⟨α, γ, hα, hγ, hq⟩ := circlePt_cone e has hst h
    exact fm_of_combo (norm_circlePt e a) (norm_circlePt e s) (norm_circlePt e t) hα hγ hq

/-! ## Orientation in `ℂ` coordinates and the quadrilateral inequality -/

/-- The 2D cross product in `ℂ ≅ ℝ²`. -/
def planeCross (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

/-- Twice the signed area of the triangle `p q r`. -/
def planeOrient (p q r : ℂ) : ℝ := planeCross (q - p) (r - p)

theorem planeOrient_cyclic (p q r : ℂ) : planeOrient p q r = planeOrient q r p := by
  unfold planeOrient planeCross; simp only [Complex.sub_re, Complex.sub_im]; ring

theorem planeOrient_eq_sum (p q r : ℂ) :
    planeOrient p q r = planeCross p q + planeCross q r + planeCross r p := by
  unfold planeOrient planeCross; simp only [Complex.sub_re, Complex.sub_im]; ring

theorem planeOrient_of_combo {p q r : ℂ} {α γ : ℝ} (h : q = α • p + γ • r) :
    planeOrient p q r = (α + γ - 1) * planeCross p r := by
  subst h
  unfold planeOrient planeCross
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul]
  ring

theorem planeOrient_quad (A B C D : ℂ) :
    planeOrient A B D + planeOrient B C D = planeOrient A B C + planeOrient A C D := by
  unfold planeOrient planeCross; simp only [Complex.sub_re, Complex.sub_im]; ring

/-- The affine dependency of four points of the plane. -/
theorem planeOrient_smul_identity (A B C D : ℂ) :
    planeOrient B C D • A + planeOrient A B D • C =
      planeOrient A C D • B + planeOrient A B C • D := by
  apply Complex.ext <;>
  · simp only [planeOrient, planeCross, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring

theorem re_circlePt (θ : ℝ) : (e (circlePt e θ)).re = ‖dirV e θ‖⁻¹ * Real.cos θ := by
  rw [circlePt_eq, map_smul]
  unfold dirV
  rw [LinearEquiv.apply_symm_apply, Complex.smul_re, Complex.exp_ofReal_mul_I_re, smul_eq_mul]

theorem im_circlePt (θ : ℝ) : (e (circlePt e θ)).im = ‖dirV e θ‖⁻¹ * Real.sin θ := by
  rw [circlePt_eq, map_smul]
  unfold dirV
  rw [LinearEquiv.apply_symm_apply, Complex.smul_im, Complex.exp_ofReal_mul_I_im, smul_eq_mul]

theorem planeCross_circlePt (x y : ℝ) :
    planeCross (e (circlePt e x)) (e (circlePt e y)) =
      ‖dirV e x‖⁻¹ * ‖dirV e y‖⁻¹ * Real.sin (y - x) := by
  unfold planeCross
  rw [re_circlePt, im_circlePt, re_circlePt, im_circlePt, Real.sin_sub]
  ring

theorem planeCross_circlePt_nonneg {x y : ℝ} (h1 : x ≤ y) (h2 : y ≤ x + π) :
    0 ≤ planeCross (e (circlePt e x)) (e (circlePt e y)) := by
  rw [planeCross_circlePt]
  exact mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))

theorem planeCross_circlePt_pos {x y : ℝ} (h1 : x < y) (h2 : y < x + π) :
    0 < planeCross (e (circlePt e x)) (e (circlePt e y)) := by
  rw [planeCross_circlePt]
  have hx := norm_pos_iff.mpr (dirV_ne_zero e x)
  have hy := norm_pos_iff.mpr (dirV_ne_zero e y)
  exact mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

theorem map_combo {p q r : V} {α γ : ℝ} (h : q = α • p + γ • r) : e q = α • e p + γ • e r := by
  rw [h, map_add, map_smul, map_smul]

theorem planeOrient_nonneg_of_lt_pi {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) (hz : z < x + π) :
    0 ≤ planeOrient (e (circlePt e x)) (e (circlePt e y)) (e (circlePt e z)) := by
  obtain ⟨α, γ, hα, hγ, h⟩ := circlePt_cone e hxy hyz hz
  have hσ := one_le_of_combo (norm_circlePt e x) (norm_circlePt e y) (norm_circlePt e z) hα hγ h
  rw [planeOrient_of_combo (map_combo e h)]
  exact mul_nonneg (by linarith) (planeCross_circlePt_nonneg e (by linarith) (by linarith))

/-- Three points of the circle in counterclockwise order within one turn are positively oriented. -/
theorem planeOrient_nonneg {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) (hzx : z ≤ x + 2 * π) :
    0 ≤ planeOrient (e (circlePt e x)) (e (circlePt e y)) (e (circlePt e z)) := by
  by_cases h1 : x + π < y
  · have := planeOrient_nonneg_of_lt_pi e hyz hzx (by linarith)
    rw [circlePt_add_two_pi] at this
    rw [planeOrient_cyclic]; exact this
  by_cases h2 : y + π < z
  · have := planeOrient_nonneg_of_lt_pi e hzx (by linarith : x + 2 * π ≤ y + 2 * π) (by linarith)
    rw [circlePt_add_two_pi, circlePt_add_two_pi] at this
    rw [planeOrient_cyclic, planeOrient_cyclic]; exact this
  by_cases h3 : z < x + π
  · exact planeOrient_nonneg_of_lt_pi e hxy hyz h3
  simp only [not_lt] at h1 h2 h3
  rw [planeOrient_eq_sum]
  have c1 := planeCross_circlePt_nonneg e hxy h1
  have c2 := planeCross_circlePt_nonneg e hyz h2
  have c3 : 0 ≤ planeCross (e (circlePt e z)) (e (circlePt e x)) := by
    have := planeCross_circlePt_nonneg e hzx (by linarith : x + 2 * π ≤ z + π)
    rwa [circlePt_add_two_pi] at this
  linarith

theorem one_sub_div_eq {p q δ : ℝ} (hδ : δ ≠ 0) (h : δ = p + q) : 1 - p / δ = q / δ := by
  rw [eq_div_iff hδ, sub_mul, div_mul_cancel₀ _ hδ]; linarith

/-- The diagonals of a positively oriented quadrilateral with nonzero area meet. -/
theorem exists_combo_of_orient {A B C D : ℂ} (h1 : 0 ≤ planeOrient A B C)
    (h2 : 0 ≤ planeOrient A C D) (h3 : 0 ≤ planeOrient A B D) (h4 : 0 ≤ planeOrient B C D)
    (hδ : 0 < planeOrient A B D + planeOrient B C D) :
    ∃ l m : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ 0 ≤ m ∧ m ≤ 1 ∧ (1 - l) • A + l • C = (1 - m) • B + m • D := by
  have hsum := planeOrient_quad A B C D
  refine ⟨planeOrient A B D / (planeOrient A B D + planeOrient B C D),
    planeOrient A B C / (planeOrient A B D + planeOrient B C D),
    div_nonneg h3 hδ.le, ?_, div_nonneg h1 hδ.le, ?_, ?_⟩
  · rw [div_le_one hδ]; linarith
  · rw [div_le_one hδ]; linarith
  · rw [one_sub_div_eq hδ.ne' rfl, one_sub_div_eq hδ.ne' hsum]
    simp only [div_eq_inv_mul, mul_smul, ← smul_add]
    rw [planeOrient_smul_identity]

theorem exists_diag_point {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hda : d ≤ a + 2 * π) :
    ∃ l m : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ 0 ≤ m ∧ m ≤ 1 ∧
      (1 - l) • circlePt e a + l • circlePt e c = (1 - m) • circlePt e b + m • circlePt e d := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · exact ⟨0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, by simp⟩
  rcases eq_or_lt_of_le hbc with rfl | hbc'
  · exact ⟨1, 0, zero_le_one, le_rfl, le_rfl, zero_le_one, by simp⟩
  rcases eq_or_lt_of_le hcd with rfl | hcd'
  · exact ⟨1, 1, zero_le_one, le_rfl, zero_le_one, le_rfl, by simp⟩
  have o1 := planeOrient_nonneg e hab hbc (by linarith)
  have o2 := planeOrient_nonneg e (hab.trans hbc) hcd hda
  have o3 := planeOrient_nonneg e hab (hbc.trans hcd) hda
  have o4 := planeOrient_nonneg e hbc hcd (by linarith)
  have hsum := planeOrient_quad (e (circlePt e a)) (e (circlePt e b)) (e (circlePt e c))
    (e (circlePt e d))
  suffices ∃ l m : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ 0 ≤ m ∧ m ≤ 1 ∧
      (1 - l) • e (circlePt e a) + l • e (circlePt e c) =
        (1 - m) • e (circlePt e b) + m • e (circlePt e d) by
    obtain ⟨l, m, h1, h2, h3, h4, h⟩ := this
    refine ⟨l, m, h1, h2, h3, h4, e.injective ?_⟩
    simp only [map_add, map_smul]
    exact h
  rcases (add_nonneg o3 o4).lt_or_eq with hδ | hδ
  · exact exists_combo_of_orient o1 o2 o3 o4 hδ
  have hABC : planeOrient (e (circlePt e a)) (e (circlePt e b)) (e (circlePt e c)) = 0 := by
    linarith
  have hACD : planeOrient (e (circlePt e a)) (e (circlePt e c)) (e (circlePt e d)) = 0 := by
    linarith
  rcases lt_trichotomy (c - a) π with hc | hc | hc
  · -- the four points are collinear and `B` lies on `[A, C]`
    obtain ⟨α, γ, hα, hγ, hB⟩ := circlePt_cone e hab hbc (by linarith)
    have hσ : α + γ = 1 := by
      rw [planeOrient_of_combo (map_combo e hB)] at hABC
      have hpos := planeCross_circlePt_pos e (by linarith : a < c) (by linarith : c < a + π)
      rcases mul_eq_zero.mp hABC with h | h
      · linarith
      · linarith
    refine ⟨γ, 0, hγ, by linarith, le_rfl, zero_le_one, ?_⟩
    rw [map_combo e hB, show α = 1 - γ by linarith]
    simp
  · -- `C = -A`, so `A, B, C` cannot be collinear
    have hc' : c = a + π := by linarith
    have h2 : planeOrient (e (circlePt e a)) (e (circlePt e b)) (e (circlePt e c)) =
        2 * planeCross (e (circlePt e a)) (e (circlePt e b)) := by
      rw [hc', circlePt_add_pi, map_neg]
      unfold planeOrient planeCross
      simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im]
      ring
    have hpos := planeCross_circlePt_pos e hab' (by linarith : b < a + π)
    linarith
  · -- the four points are collinear and `D` lies on `[A, C]`
    obtain ⟨α, γ, hα, hγ, hD⟩ := circlePt_cone e hcd hda (by linarith : a + 2 * π < c + π)
    have hcross := planeCross_circlePt_pos e (by linarith : c < a + 2 * π)
      (by linarith : a + 2 * π < c + π)
    rw [circlePt_add_two_pi] at hD hcross
    have hσ : α + γ = 1 := by
      have h' : planeOrient (e (circlePt e c)) (e (circlePt e d)) (e (circlePt e a)) = 0 := by
        rw [← planeOrient_cyclic]; exact hACD
      rw [planeOrient_of_combo (map_combo e hD)] at h'
      rcases mul_eq_zero.mp h' with h | h
      · linarith
      · linarith
    refine ⟨α, 1, hα, by linarith, zero_le_one, le_rfl, ?_⟩
    rw [map_combo e hD, show γ = 1 - α by linarith]
    simp only [sub_self, zero_smul, one_smul, zero_add]
    abel

/-- Two triangle inequalities through a common point of the diagonals. -/
theorem seg_ineq {A B C D : V} {l m : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (h : (1 - l) • A + l • C = (1 - m) • B + m • D) :
    ‖B - A‖ + ‖D - C‖ ≤ ‖C - A‖ + ‖D - B‖ ∧ ‖C - B‖ + ‖D - A‖ ≤ ‖C - A‖ + ‖D - B‖ := by
  set o := (1 - l) • A + l • C with ho
  have h1 : o - A = l • (C - A) := by rw [ho]; module
  have h2 : C - o = (1 - l) • (C - A) := by rw [ho]; module
  have h3 : B - o = m • (B - D) := by rw [h]; module
  have h4 : D - o = (1 - m) • (D - B) := by rw [h]; module
  have n1 : ‖o - A‖ = l * ‖C - A‖ := by rw [h1, norm_smul, Real.norm_of_nonneg hl0]
  have n2 : ‖C - o‖ = (1 - l) * ‖C - A‖ := by
    rw [h2, norm_smul, Real.norm_of_nonneg (by linarith)]
  have n3 : ‖B - o‖ = m * ‖D - B‖ := by rw [h3, norm_smul, Real.norm_of_nonneg hm0, norm_sub_rev]
  have n4 : ‖D - o‖ = (1 - m) * ‖D - B‖ := by
    rw [h4, norm_smul, Real.norm_of_nonneg (by linarith)]
  have t1 := norm_sub_le_norm_sub_add_norm_sub B o A
  have t2 := norm_sub_le_norm_sub_add_norm_sub D o C
  have t3 := norm_sub_le_norm_sub_add_norm_sub C o B
  have t4 := norm_sub_le_norm_sub_add_norm_sub D o A
  rw [norm_sub_rev o C] at t2
  rw [norm_sub_rev o B] at t3
  constructor <;> linarith

/-- The quadrilateral inequality (R4) for four points of the circle in counterclockwise order. -/
theorem quadrilateral {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hda : d ≤ a + 2 * π) :
    ‖circlePt e b - circlePt e a‖ + ‖circlePt e d - circlePt e c‖ ≤
        ‖circlePt e c - circlePt e a‖ + ‖circlePt e d - circlePt e b‖ ∧
      ‖circlePt e c - circlePt e b‖ + ‖circlePt e d - circlePt e a‖ ≤
        ‖circlePt e c - circlePt e a‖ + ‖circlePt e d - circlePt e b‖ := by
  obtain ⟨l, m, hl0, hl1, hm0, hm1, h⟩ := exists_diag_point e hab hbc hcd hda
  exact seg_ineq hl0 hl1 hm0 hm1 h

/-! ## The constant Λ -/

theorem bddAbove_lambdaSet :
    BddAbove {r : ℝ | ∃ u v : V, ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ r = ‖u + v‖ + ‖u - v‖} := by
  refine ⟨4, ?_⟩
  rintro r ⟨u, v, hu, hv, rfl⟩
  have h1 := norm_add_le u v
  have h2 := norm_sub_le u v
  linarith

theorem le_bigLambda {u v : V} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : ‖u + v‖ + ‖u - v‖ ≤ bigLambda V :=
  le_csSup bddAbove_lambdaSet ⟨u, v, hu, hv, rfl⟩

theorem bigLambda_le_four : bigLambda V ≤ 4 := by
  refine csSup_le ?_ ?_
  · exact ⟨_, 0, 0, by simp, by simp, rfl⟩
  rintro r ⟨u, v, hu, hv, rfl⟩
  have h1 := norm_add_le u v
  have h2 := norm_sub_le u v
  linarith

theorem exists_unit_of_finrank (hdim : Module.finrank ℝ V = 2) : ∃ x : V, ‖x‖ = 1 := by
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < Module.finrank ℝ V)
  refine ⟨‖x‖⁻¹ • x, ?_⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem two_le_bigLambda (hdim : Module.finrank ℝ V = 2) : 2 ≤ bigLambda V := by
  obtain ⟨x, hx⟩ := exists_unit_of_finrank hdim
  have := le_bigLambda (u := x) (v := 0) hx.le (by simp)
  rw [add_zero, sub_zero, hx] at this
  linarith

/-- `Λ ≥ 2J`, so the theorem of Gao and Lau gives `Λ ≥ 2√2`. -/
theorem two_sqrt_two_le_bigLambda (hdim : Module.finrank ℝ V = 2) (hJames : √2 ≤ jamesConst V) :
    2 * √2 ≤ bigLambda V := by
  obtain ⟨x, hx⟩ := exists_unit_of_finrank hdim
  have hJ : jamesConst V ≤ bigLambda V / 2 := by
    refine csSup_le ?_ ?_
    · exact ⟨_, x, x, hx, hx, rfl⟩
    rintro r ⟨u, v, hu, hv, rfl⟩
    have := le_bigLambda (u := u) (v := v) hu.le hv.le
    have h1 := min_le_left ‖u + v‖ ‖u - v‖
    have h2 := min_le_right ‖u + v‖ ‖u - v‖
    linarith
  linarith

/-- Replacing `u = c w` (`0 ≤ c ≤ 1`) by `w` does not decrease `‖u + v‖ + ‖u - v‖`. -/
theorem norm_add_add_norm_sub_le_of_smul {u w : V} (v : V) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hu : u = c • w) : ‖u + v‖ + ‖u - v‖ ≤ ‖w + v‖ + ‖w - v‖ := by
  have e1 : u + v = ((1 + c) / 2) • (w + v) + ((1 - c) / 2) • (v - w) := by rw [hu]; module
  have e2 : u - v = ((1 + c) / 2) • (w - v) + ((1 - c) / 2) • (-(w + v)) := by rw [hu]; module
  have n1 := norm_add_le (((1 + c) / 2) • (w + v)) (((1 - c) / 2) • (v - w))
  have n2 := norm_add_le (((1 + c) / 2) • (w - v)) (((1 - c) / 2) • (-(w + v)))
  rw [← e1, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
    Real.norm_of_nonneg (by linarith), norm_sub_rev v w] at n1
  rw [← e2, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
    Real.norm_of_nonneg (by linarith), norm_neg] at n2
  linarith

theorem exists_unit_smul (u : V) (hu : ‖u‖ ≤ 1) (w0 : V) (hw0 : ‖w0‖ = 1) :
    ∃ w : V, ‖w‖ = 1 ∧ ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ u = c • w := by
  rcases eq_or_ne u 0 with rfl | hu0
  · exact ⟨w0, hw0, 0, le_rfl, zero_le_one, by simp⟩
  · have hn := norm_ne_zero_iff.mpr hu0
    refine ⟨‖u‖⁻¹ • u, ?_, ‖u‖, norm_nonneg _, hu, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    · rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

theorem four_chords {t0 t1 t2 t3 t4 : ℝ} (h1 : t0 ≤ t1) (h2 : t1 ≤ t2) (h3 : t2 ≤ t3)
    (h4 : t3 ≤ t4) :
    ‖circlePt e t1 - circlePt e t0‖ + ‖circlePt e t2 - circlePt e t1‖ +
      ‖circlePt e t3 - circlePt e t2‖ + ‖circlePt e t4 - circlePt e t3‖ ≤ arcLen e t0 t4 := by
  rw [← arcLen_add e (h1.trans (h2.trans h3)) h4, ← arcLen_add e (h1.trans h2) h3,
    ← arcLen_add e h1 h2]
  have := dist_le_arcLen e h1
  have := dist_le_arcLen e h2
  have := dist_le_arcLen e h3
  have := dist_le_arcLen e h4
  linarith

/-- The inscribed parallelogram with vertices `±u, ±v` has perimeter at most `perimeter e`. -/
theorem norm_add_add_norm_sub_le_of_unit {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u + v‖ + ‖u - v‖ ≤ perimeter e / 2 := by
  obtain ⟨α, -, hα⟩ := exists_angle e u hu
  obtain ⟨β0, ⟨hβ0, hβ1⟩, hβ'⟩ := exists_angle e v hv
  obtain ⟨α', ⟨hα0, hα1⟩, hα'⟩ := exists_angle e u hu
  obtain ⟨β, hβ1, hβ2, hβ⟩ : ∃ β, α' ≤ β ∧ β < α' + 2 * π ∧ circlePt e β = v := by
    rcases le_or_gt α' β0 with h | h
    · exact ⟨β0, h, by linarith, hβ'⟩
    · exact ⟨β0 + 2 * π, by linarith, by linarith, by rw [circlePt_add_two_pi, hβ']⟩
  clear hα
  have hP := arcLen_full e α'
  rcases le_or_gt β (α' + π) with h | h
  · have := four_chords e hβ1 h (by linarith : α' + π ≤ β + π) (by linarith : β + π ≤ α' + 2 * π)
    rw [hP, circlePt_add_pi, circlePt_add_pi, circlePt_add_two_pi, hα', hβ] at this
    rw [show -u - v = -(u + v) by abel, norm_neg, show -v - -u = u - v by abel,
      sub_neg_eq_add, norm_sub_rev v u] at this
    linarith
  · have hγ : circlePt e (β - π) = -v := by
      have := circlePt_add_pi e (β - π)
      rw [sub_add_cancel, hβ] at this
      rw [this, neg_neg]
    have := four_chords e (by linarith : α' ≤ β - π) (by linarith : β - π ≤ α' + π)
      (by linarith : α' + π ≤ β) (by linarith : β ≤ α' + 2 * π)
    rw [hP, hγ, circlePt_add_pi, circlePt_add_two_pi, hα', hβ] at this
    rw [show -v - u = -(u + v) by abel, norm_neg, show -u - -v = -(u - v) by abel, norm_neg,
      sub_neg_eq_add, add_comm v u] at this
    linarith

/-- `Λ ≤ L`: the maximum is attained at points of the sphere, and then the inscribed parallelogram is a monotone
polygonal walk around the circle (Fact M). -/
theorem bigLambda_le_half_perimeter : bigLambda V ≤ perimeter e / 2 := by
  refine csSup_le ?_ ?_
  · exact ⟨_, 0, 0, by simp, by simp, rfl⟩
  rintro r ⟨u, v, hu, hv, rfl⟩
  obtain ⟨w, hw, c, hc0, hc1, hcw⟩ := exists_unit_smul u hu _ (norm_circlePt e 0)
  obtain ⟨z, hz, c', hc0', hc1', hcz⟩ := exists_unit_smul v hv _ (norm_circlePt e 0)
  calc ‖u + v‖ + ‖u - v‖ ≤ ‖w + v‖ + ‖w - v‖ := norm_add_add_norm_sub_le_of_smul v hc0 hc1 hcw
    _ = ‖v + w‖ + ‖v - w‖ := by rw [add_comm w v, norm_sub_rev w v]
    _ ≤ ‖z + w‖ + ‖z - w‖ := norm_add_add_norm_sub_le_of_smul w hc0' hc1' hcz
    _ ≤ perimeter e / 2 := norm_add_add_norm_sub_le_of_unit e hz hw

end FreezeTag
