import FreezeTag.PropGGeomAux

/-!
# The octagon bound of Proposition G

`octagon_core` is `exists_octagon` with `Fact1` (for one `e` and `m = 7`) and `octagonBound`
unfolded. The proof follows the docstring of `FreezeTag/PropGGeom.lean`: extremal pair `u, v`,
norming functionals `fp, fm` of `u + v` and `u - v`, coordinates `(fp x, fm x)`, the octagon with
vertices `ptOf ... (octA su sv i) (octB su sv i)`, and the bound `‖w‖ ≤ |λ| + |μ|` for each side
direction `w = λ p + μ q`.
-/

open Real Set

set_option linter.unusedSectionVars false

noncomputable section

namespace FreezeTag.Octagon

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem octagon_core [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2) (e : V ≃ₗ[ℝ] ℂ)
    (hF : ∀ q : Fin 8 → V, Metric.closedBall (0 : V) 1 ⊆ convexHull ℝ (Set.range q) →
      (∀ i : Fin 8, ∃ f : V →L[ℝ] ℝ, f ≠ 0 ∧ f (q (i + 1)) = f (q i) ∧ ∀ j, f (q j) ≤ f (q i)) →
      perimeter e ≤ ∑ i, ‖q (i + 1) - q i‖)
    (hJames : √2 ≤ jamesConst V) :
    ∃ A B al be : ℝ,
      (A ≤ 2 ∧ B ≤ 2 ∧ (28284271 : ℝ) / 10000000 ≤ A + B ∧ |al| ≤ 2 - A ∧ |be| ≤ 2 - B) ∧
      A + B = bigLambda V ∧
      perimeter e / 2 ≤
        (A + B - 2) * (min (2 * |be| + A * |B - be|) (2 * |be| + A * |B + be|) / (A * B - al * be) +
            min (2 * |al| + B * |A - al|) (2 * |al| + B * |A + al|) / (A * B - al * be)) +
          (2 - (A + B + al + be) / 2) *
            (min (2 * (A + be) + A * |A - al + be - B|) (2 * (B + al) + B * |A - al + be - B|) /
              (A * B - al * be)) +
          (2 - (A + B - al - be) / 2) *
            (min (2 * (A - be) + A * |be + B - A - al|) (2 * (B - al) + B * |be + B - A - al|) /
              (A * B - al * be)) := by
  classical
  /- Step 1: the extremal pair and `A, B`. -/
  obtain ⟨u, v, hu, hv, hmax⟩ := exists_extremal_pair (V := V)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, ‖u + v‖ = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ‖u - v‖ = B := ⟨_, rfl⟩
  rw [hA, hB] at hmax
  have hL := two_sqrt_two_le_bigLambda hdim hJames
  have hsq : (28284271 : ℝ) / 20000000 ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hlam : (28284271 : ℝ) / 10000000 ≤ A + B := by linarith
  have hA2 : A ≤ 2 := by
    rw [← hA]
    exact (norm_add_le u v).trans (by linarith)
  have hB2 : B ≤ 2 := by
    rw [← hB]
    exact (norm_sub_le u v).trans (by linarith)
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hA0' : A ≠ 0 := hA0.ne'
  have hB0' : B ≠ 0 := hB0.ne'
  /- Step 2: norming functionals and the parameters `al, be`. -/
  obtain ⟨fp, hfp1, hfpA⟩ := exists_dual_vector ℝ (u + v) (by rw [hA]; exact hA0')
  obtain ⟨fm, hfm1, hfmB⟩ := exists_dual_vector ℝ (u - v) (by rw [hB]; exact hB0')
  replace hfpA : fp (u + v) = A := by rw [hfpA, hA]; rfl
  replace hfmB : fm (u - v) = B := by rw [hfmB, hB]; rfl
  obtain ⟨al, hal⟩ : ∃ al : ℝ, fp (u - v) = al := ⟨_, rfl⟩
  obtain ⟨be, hbe⟩ : ∃ be : ℝ, fm (u + v) = be := ⟨_, rfl⟩
  have hbd : ∀ f : V →L[ℝ] ℝ, ‖f‖ = 1 → ∀ x : V, ‖x‖ ≤ 1 → -1 ≤ f x ∧ f x ≤ 1 :=
    fun f hf x hx => abs_le.mp ((abs_apply_le hf x).trans hx)
  have hp1 : fp u + fp v = A := by rw [← map_add]; exact hfpA
  have hp2 : fp u - fp v = al := by rw [← map_sub]; exact hal
  have hm1 : fm u + fm v = be := by rw [← map_add]; exact hbe
  have hm2 : fm u - fm v = B := by rw [← map_sub]; exact hfmB
  have hpu : fp u = (A + al) / 2 := by linarith
  have hpv : fp v = (A - al) / 2 := by linarith
  have hmu : fm u = (be + B) / 2 := by linarith
  have hmv : fm v = (be - B) / 2 := by linarith
  obtain ⟨hpu1, hpu2⟩ := hbd fp hfp1 u hu
  obtain ⟨hpv1, hpv2⟩ := hbd fp hfp1 v hv
  obtain ⟨hmu1, hmu2⟩ := hbd fm hfm1 u hu
  obtain ⟨hmv1, hmv2⟩ := hbd fm hfm1 v hv
  have hal2 : |al| ≤ 2 - A := abs_le.mpr ⟨by linarith, by linarith⟩
  have hbe2 : |be| ≤ 2 - B := abs_le.mpr ⟨by linarith, by linarith⟩
  have hD : 0 < A * B - al * be := by
    have h1 : al * be ≤ |al| * |be| := by rw [← abs_mul]; exact le_abs_self _
    have h2 : |al| * |be| ≤ (2 - A) * (2 - B) := mul_le_mul hal2 hbe2 (abs_nonneg _) (by linarith)
    nlinarith
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, A * B - al * be = D := ⟨_, rfl⟩
  rw [hDdef] at hD
  have hD0 : D ≠ 0 := hD.ne'
  /- The octagon parameters `su, sv`. -/
  obtain ⟨su, hsu⟩ : ∃ su : ℝ, (A + B + al + be) / 2 = su := ⟨_, rfl⟩
  obtain ⟨sv, hsv⟩ : ∃ sv : ℝ, (A + B - al - be) / 2 = sv := ⟨_, rfl⟩
  have hsusv : su + sv = A + B := by linarith
  have hsu0 : 0 < su := by
    have := neg_abs_le al
    have := neg_abs_le be
    linarith
  have hsv0 : 0 < sv := by
    have := le_abs_self al
    have := le_abs_self be
    linarith
  have hsu2 : su ≤ 2 := by linarith
  have hsv2 : sv ≤ 2 := by linarith
  have hl : 2 < su + sv := by linarith
  /- Step 4: the unit ball lies in the octagon. -/
  have hcs : ∀ x : V, ‖x‖ ≤ 1 → fp x + fm x ≤ su := by
    intro x hx
    have h1 := le_bigLambda hx hv
    have h2 : fp (x + v) ≤ ‖x + v‖ := (le_abs_self _).trans (abs_apply_le hfp1 _)
    have h3 : fm (x - v) ≤ ‖x - v‖ := (le_abs_self _).trans (abs_apply_le hfm1 _)
    rw [map_add] at h2
    rw [map_sub] at h3
    linarith
  have hcd : ∀ x : V, ‖x‖ ≤ 1 → fp x - fm x ≤ sv := by
    intro x hx
    have h1 := le_bigLambda hu hx
    have h2 : fp (u + x) ≤ ‖u + x‖ := (le_abs_self _).trans (abs_apply_le hfp1 _)
    have h3 : fm (u - x) ≤ ‖u - x‖ := (le_abs_self _).trans (abs_apply_le hfm1 _)
    rw [map_add] at h2
    rw [map_sub] at h3
    linarith
  /- Step 3: `u + v, u - v` is a basis, so the coordinates `(fp x, fm x)` determine `x`. -/
  have hevp : ∀ s t : ℝ, fp (s • (u + v) + t • (u - v)) = s * A + t * al := by
    intro s t
    rw [map_add, map_smul, map_smul, hfpA, hal, smul_eq_mul, smul_eq_mul]
  have hevm : ∀ s t : ℝ, fm (s • (u + v) + t • (u - v)) = s * be + t * B := by
    intro s t
    rw [map_add, map_smul, map_smul, hbe, hfmB, smul_eq_mul, smul_eq_mul]
  have hDne : A * B - al * be ≠ 0 := by rw [hDdef]; exact hD0
  have hli : LinearIndependent ℝ ![u + v, u - v] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 := hevp s t
    have h2 := hevm s t
    rw [hst, map_zero] at h1 h2
    exact coeffs_eq_zero hDne h1.symm h2.symm
  have hspan : ∀ y : V, ∃ s t : ℝ, s • (u + v) + t • (u - v) = y := by
    intro y
    have htop := hli.span_eq_top_of_card_eq_finrank (by simp [hdim])
    have hy : y ∈ Submodule.span ℝ (Set.range ![u + v, u - v]) := by
      rw [htop]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy
    exact ⟨c 0, c 1, by rw [← hc, Fin.sum_univ_two]; rfl⟩
  have hext : ∀ x y : V, fp x = fp y → fm x = fm y → x = y := by
    intro x y h1 h2
    obtain ⟨s, t, hst⟩ := hspan (x - y)
    have e1 := hevp s t
    have e2 := hevm s t
    rw [hst, map_sub, h1, sub_self] at e1
    rw [hst, map_sub, h2, sub_self] at e2
    obtain ⟨rfl, rfl⟩ := coeffs_eq_zero hDne e1.symm e2.symm
    rw [← sub_eq_zero, ← hst]
    simp
  have hpta : ∀ a b : ℝ, fp (ptOf (u + v) (u - v) A B al be D a b) = a := by
    intro a b
    rw [ptOf, hevp]
    field_simp
    rw [← hDdef]
    ring
  have hptb : ∀ a b : ℝ, fm (ptOf (u + v) (u - v) A B al be D a b) = b := by
    intro a b
    rw [ptOf, hevm]
    field_simp
    rw [← hDdef]
    ring
  /- Step 5: the vertices; Fact 1 bounds the perimeter by that of the octagon. -/
  obtain ⟨q, hq⟩ : ∃ q : Fin 8 → V,
      ∀ i, q i = ptOf (u + v) (u - v) A B al be D (octA su sv i) (octB su sv i) := ⟨_, fun _ => rfl⟩
  have hqa : ∀ i, fp (q i) = octA su sv i := fun i => by rw [hq, hpta]
  have hqb : ∀ i, fm (q i) = octB su sv i := fun i => by rw [hq, hptb]
  have hsub := octagon_hull fp fm hext hsu0 hsu2 hsv0 hsv2 hl q hqa hqb
    (fun x hx => (abs_apply_le hfp1 x).trans hx) (fun x hx => (abs_apply_le hfm1 x).trans hx)
    hcs hcd
  have hP := hF q hsub (octagon_supports fp fm hsu0 hsu2 hsv0 hsv2 hl q hqa hqb)
  /- Step 6: the edges. -/
  obtain ⟨w10, hw10⟩ : ∃ w : V, w = ptOf (u + v) (u - v) A B al be D 1 0 := ⟨_, rfl⟩
  obtain ⟨w01, hw01⟩ : ∃ w : V, w = ptOf (u + v) (u - v) A B al be D 0 1 := ⟨_, rfl⟩
  obtain ⟨w11, hw11⟩ : ∃ w : V, w = ptOf (u + v) (u - v) A B al be D 1 1 := ⟨_, rfl⟩
  obtain ⟨w1m, hw1m⟩ : ∃ w : V, w = ptOf (u + v) (u - v) A B al be D 1 (-1) := ⟨_, rfl⟩
  have hw10a : fp w10 = 1 := by rw [hw10, hpta]
  have hw10b : fm w10 = 0 := by rw [hw10, hptb]
  have hw01a : fp w01 = 0 := by rw [hw01, hpta]
  have hw01b : fm w01 = 1 := by rw [hw01, hptb]
  have hw11a : fp w11 = 1 := by rw [hw11, hpta]
  have hw11b : fm w11 = 1 := by rw [hw11, hptb]
  have hw1ma : fp w1m = 1 := by rw [hw1m, hpta]
  have hw1mb : fm w1m = -1 := by rw [hw1m, hptb]
  rw [octagon_edges fp fm hext hsu2 hsv2 hl q hqa hqb hw10a hw10b hw01a hw01b hw11a hw11b
    hw1ma hw1mb, hsusv] at hP
  /- Step 7: the side directions as combinations of two points of the unit ball. -/
  obtain ⟨p3, hp3⟩ : ∃ p : V, p = A⁻¹ • (u + v) := ⟨_, rfl⟩
  obtain ⟨p4, hp4⟩ : ∃ p : V, p = B⁻¹ • (u - v) := ⟨_, rfl⟩
  have hp3n : ‖p3‖ ≤ 1 := by
    rw [hp3, norm_smul, hA, norm_inv, Real.norm_of_nonneg hA0.le, inv_mul_cancel₀ hA0']
  have hp4n : ‖p4‖ ≤ 1 := by
    rw [hp4, norm_smul, hB, norm_inv, Real.norm_of_nonneg hB0.le, inv_mul_cancel₀ hB0']
  have hp3a : fp p3 = 1 := by rw [hp3, map_smul, hfpA, smul_eq_mul, inv_mul_cancel₀ hA0']
  have hp3b : fm p3 = be / A := by rw [hp3, map_smul, hbe, smul_eq_mul, div_eq_inv_mul]
  have hp4a : fp p4 = al / B := by rw [hp4, map_smul, hal, smul_eq_mul, div_eq_inv_mul]
  have hp4b : fm p4 = 1 := by rw [hp4, map_smul, hfmB, smul_eq_mul, inv_mul_cancel₀ hB0']
  have hAbe : 0 < A - be := by have := le_abs_self be; linarith
  have hApbe : 0 < A + be := by have := neg_abs_le be; linarith
  have hBal : 0 < B - al := by have := le_abs_self al; linarith
  have hBpal : 0 < B + al := by have := neg_abs_le al; linarith
  obtain ⟨b10, b01, b1m, b11⟩ := direction_bounds fp fm hext hu hv hp3n hp4n hA0 hB0 hD hDdef hAbe
    hApbe hBal hBpal hpu hpv hmu hmv hp3a hp3b hp4a hp4b hw10a hw10b hw01a hw01b hw11a hw11b
    hw1ma hw1mb
  /- Summing up. -/
  refine ⟨A, B, al, be, ⟨hA2, hB2, hlam, hal2, hbe2⟩, hmax, ?_⟩
  rw [hsu, hsv, hDdef]
  have hl0 : 0 ≤ A + B - 2 := by linarith
  have k10 := mul_le_mul_of_nonneg_left b10 hl0
  have k01 := mul_le_mul_of_nonneg_left b01 hl0
  have k1m := mul_le_mul_of_nonneg_left b1m (by linarith : (0 : ℝ) ≤ 2 - su)
  have k11 := mul_le_mul_of_nonneg_left b11 (by linarith : (0 : ℝ) ≤ 2 - sv)
  linarith

end FreezeTag.Octagon
