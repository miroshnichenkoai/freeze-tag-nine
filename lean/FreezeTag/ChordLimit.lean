import FreezeTag.ArcGeom

/-!
# Degenerate sets: a limit argument

A set of unit vectors is nondegenerate if no counterclockwise arc between two of its points has length `Λ`, `L`
or `2L - Λ` (`L = perimeter / 2`), for every parametrization. If every nondegenerate set of `n` points has a
schedule within `1 + Λ` that wakes each point exactly once, then every set of `n` points has such a schedule: perturb the angles to nondegenerate sets converging to the given one; the schedules, read on point
indices, take finitely many shapes, so one shape works along a subsequence, and its time is continuous in the
points.
-/

open Real Set

set_option linter.unusedSectionVars false

noncomputable section

namespace FreezeTag

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- No arc between two points of `Q` has length `Λ`, `L` or `2L - Λ`, in any parametrization. -/
def NondegSet (Q : Finset V) : Prop :=
  ∀ (e : V ≃ₗ[ℝ] ℂ) (a b : ℝ), a < b → b < a + 2 * π → circlePt e a ∈ Q → circlePt e b ∈ Q →
    arcLen e a b ≠ bigLambda V ∧ arcLen e a b ≠ perimeter e / 2 ∧ arcLen e a b ≠ perimeter e - bigLambda V

/-! ## Comparing two parametrizations -/

/-- An angle of `x` in `(c - π, c + π]`; it is continuous in `x` away from the point of angle `c + π`. -/
def angleNear (e : V ≃ₗ[ℝ] ℂ) (c : ℝ) (x : V) : ℝ :=
  c + Complex.arg (Complex.exp (-(c * Complex.I)) * e x)

theorem angleNear_mem (e : V ≃ₗ[ℝ] ℂ) (c : ℝ) (x : V) : angleNear e c x ∈ Ioc (c - π) (c + π) :=
  ⟨by unfold angleNear; linarith [Complex.neg_pi_lt_arg (Complex.exp (-(c * Complex.I)) * e x)],
    by unfold angleNear; linarith [Complex.arg_le_pi (Complex.exp (-(c * Complex.I)) * e x)]⟩

theorem exp_mul_exp_neg_mul (e : V ≃ₗ[ℝ] ℂ) (c : ℝ) (x : V) :
    Complex.exp (c * Complex.I) * (Complex.exp (-(c * Complex.I)) * e x) = e x := by
  rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

theorem circlePt_angleNear (e : V ≃ₗ[ℝ] ℂ) (c : ℝ) {x : V} (hx : ‖x‖ = 1) :
    circlePt e (angleNear e c x) = x := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hex : e x ≠ 0 := by rwa [Ne, LinearEquiv.map_eq_zero_iff]
  have hz' := exp_mul_exp_neg_mul e c x
  unfold angleNear
  set z := Complex.exp (-(c * Complex.I)) * e x with hz
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr (mul_ne_zero (Complex.exp_ne_zero _) hex)
  apply circlePt_of_dirV_eq e hx (inv_pos.mpr hzn)
  unfold dirV
  have h3 : Complex.exp (↑(Complex.arg z) * Complex.I) = (‖z‖ : ℂ)⁻¹ * z := by
    rw [eq_inv_mul_iff_mul_eq₀ (by exact_mod_cast hzn.ne'), Complex.norm_mul_exp_arg_mul_I]
  have h2 : Complex.exp (((c + Complex.arg z : ℝ) : ℂ) * Complex.I) = (‖z‖⁻¹ : ℝ) • e x := by
    rw [Complex.real_smul, Complex.ofReal_add, add_mul, Complex.exp_add, h3, Complex.ofReal_inv]
    calc Complex.exp (↑c * Complex.I) * ((‖z‖ : ℂ)⁻¹ * z)
        = (‖z‖ : ℂ)⁻¹ * (Complex.exp (↑c * Complex.I) * z) := by ring
      _ = _ := by rw [hz']
  rw [h2, map_smul, LinearEquiv.symm_apply_apply]

theorem continuousAt_angleNear (e : V ≃ₗ[ℝ] ℂ) (c : ℝ) {x : V} (hx : ‖x‖ = 1)
    (hxc : x ≠ circlePt e (c + π)) : ContinuousAt (angleNear e c) x := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hex : e x ≠ 0 := by rwa [Ne, LinearEquiv.map_eq_zero_iff]
  have hslit : Complex.exp (-(c * Complex.I)) * e x ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_contra hcon
    simp only [not_or, not_lt, ne_eq, not_not] at hcon
    obtain ⟨hre, him⟩ := hcon
    have hz' := exp_mul_exp_neg_mul e c x
    set z := Complex.exp (-(c * Complex.I)) * e x with hz
    have hz0 : z ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hex
    set r := z.re with hr
    have hzr : z = (r : ℂ) := Complex.ext (by simp [hr]) (by simp [him])
    have hr0 : r < 0 := lt_of_le_of_ne hre (fun h => hz0 (by rw [hzr, h, Complex.ofReal_zero]))
    have hex' : e x = Complex.exp (c * Complex.I) * (r : ℂ) := by rw [← hzr, hz']
    have hd : dirV e c = (-r)⁻¹ • (-x) := by
      apply e.injective
      rw [show e (dirV e c) = Complex.exp (c * Complex.I) by simp [dirV]]
      rw [map_smul, map_neg, hex', Complex.real_smul]
      have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne
      push_cast
      field_simp
    have hc : circlePt e c = -x :=
      circlePt_of_dirV_eq e (by rw [norm_neg, hx]) (inv_pos.mpr (by linarith)) hd
    apply hxc
    rw [circlePt_add_pi, hc, neg_neg]
  have he : Continuous (fun y : V => e y) := LinearMap.continuous_of_finiteDimensional (e : V →ₗ[ℝ] ℂ)
  show ContinuousAt (fun y => c + Complex.arg (Complex.exp (-(c * Complex.I)) * e y)) x
  have hg : ContinuousAt (fun y : V => Complex.exp (-(c * Complex.I)) * e y) x :=
    continuousAt_const.mul he.continuousAt
  exact continuousAt_const.add (ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg hslit) hg)

/-- An arc of one parametrization is an arc of another one, between the same two points. -/
theorem arc_transfer (e e' : V ≃ₗ[ℝ] ℂ) {a b : ℝ} (hab : a < b) (hb : b < a + 2 * π) :
    ∃ α β : ℝ, α < β ∧ β < α + 2 * π ∧
      ((circlePt e α = circlePt e' a ∧ circlePt e β = circlePt e' b) ∨
        (circlePt e α = circlePt e' b ∧ circlePt e β = circlePt e' a)) ∧
      arcLen e' a b = arcLen e α β := by
  set b' := (b + (a + 2 * π)) / 2 with hb'
  have hb1 : b < b' := by linarith
  have hb2 : b' < a + 2 * π := by linarith
  obtain ⟨c, -, hc⟩ := exists_angle e (-circlePt e' b') (by rw [norm_neg, norm_circlePt])
  have hcut : circlePt e (c + π) = circlePt e' b' := by rw [circlePt_add_pi, hc, neg_neg]
  set ψ : ℝ → ℝ := fun t => angleNear e c (circlePt e' t) with hψ
  have hψpt : ∀ t, circlePt e (ψ t) = circlePt e' t := fun t =>
    circlePt_angleNear e c (norm_circlePt e' t)
  have hψmem : ∀ t, ψ t ∈ Ioc (c - π) (c + π) := fun t => angleNear_mem e c _
  have hcont' : Continuous (circlePt e') := (lipschitz_circlePt e').choose_spec.continuous
  have hψc : ContinuousOn ψ (Icc a b) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.comp (g := angleNear e c) _ hcont'.continuousAt
    apply continuousAt_angleNear e c (norm_circlePt e' t)
    rw [hcut]
    intro h
    have := circlePt_injOn e' a ⟨ht.1, by linarith [ht.2]⟩ ⟨by linarith, hb2⟩ h
    linarith [ht.2]
  have hψi : InjOn ψ (Icc a b) := by
    intro s hs t ht hst
    have h := congrArg (circlePt e) hst
    rw [hψpt, hψpt] at h
    exact circlePt_injOn e' a ⟨hs.1, by linarith [hs.2]⟩ ⟨ht.1, by linarith [ht.2]⟩ h
  have hEq : EqOn (circlePt e') (circlePt e ∘ ψ) (Icc a b) := fun t _ => (hψpt t).symm
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' hab.le hψc hψi with hm | hm
  · have himg : ψ '' Icc a b = Icc (ψ a) (ψ b) := by
      apply Subset.antisymm
      · rintro _ ⟨t, ht, rfl⟩
        exact ⟨hm.monotoneOn ha ht ht.1, hm.monotoneOn ht hb ht.2⟩
      · exact intermediate_value_Icc hab.le hψc
    refine ⟨ψ a, ψ b, hm ha hb hab, ?_, Or.inl ⟨hψpt a, hψpt b⟩, ?_⟩
    · linarith [(hψmem a).1, (hψmem b).2]
    · unfold arcLen
      rw [eVariationOn.eq_of_eqOn hEq, eVariationOn.comp_eq_of_monotoneOn _ _ hm.monotoneOn, himg]
  · have himg : ψ '' Icc a b = Icc (ψ b) (ψ a) := by
      apply Subset.antisymm
      · rintro _ ⟨t, ht, rfl⟩
        exact ⟨hm.antitoneOn ht hb ht.2, hm.antitoneOn ha ht ht.1⟩
      · exact intermediate_value_Icc' hab.le hψc
    refine ⟨ψ b, ψ a, hm ha hb hab, ?_, Or.inr ⟨hψpt b, hψpt a⟩, ?_⟩
    · linarith [(hψmem b).1, (hψmem a).2]
    · unfold arcLen
      rw [eVariationOn.eq_of_eqOn hEq, eVariationOn.comp_eq_of_antitoneOn _ _ hm.antitoneOn, himg]

/-- The perimeter does not depend on the parametrization. -/
theorem perimeter_eq_of (e e' : V ≃ₗ[ℝ] ℂ) : perimeter e' = perimeter e := by
  obtain ⟨α, β, hαβ, hβ, hpts, hlen⟩ :=
    arc_transfer e e' (a := 0) (b := π) pi_pos (by linarith [pi_pos])
  have h := circlePt_add_pi e' 0
  rw [zero_add] at h
  have hneg : circlePt e β = -circlePt e α := by
    rcases hpts with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, h]
    · rw [h1, h2, h, neg_neg]
  have hβ' : β = α + π := by
    apply circlePt_injOn e α ⟨hαβ.le, hβ⟩ ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    rw [hneg, circlePt_add_pi]
  have h1 := arcLen_half e' 0
  have h2 := arcLen_half e α
  rw [zero_add] at h1
  rw [← hβ'] at h2
  linarith

/-- No arc between two points of `Q` has length `Λ`, `L` or `2L - Λ`, in the parametrization `e`. -/
def NondegIn (e : V ≃ₗ[ℝ] ℂ) (Q : Finset V) : Prop :=
  ∀ a b : ℝ, a < b → b < a + 2 * π → circlePt e a ∈ Q → circlePt e b ∈ Q →
    arcLen e a b ≠ bigLambda V ∧ arcLen e a b ≠ perimeter e / 2 ∧ arcLen e a b ≠ perimeter e - bigLambda V

/-- Every point of the circle has an angle in `(a, a + 2π]`. -/
theorem exists_angle_Ioc (e : V ≃ₗ[ℝ] ℂ) {x : V} (hx : ‖x‖ = 1) (a : ℝ) :
    ∃ φ ∈ Ioc a (a + 2 * π), circlePt e φ = x := by
  obtain ⟨θ, -, hθ⟩ := exists_angle e x hx
  have hp : 0 < 2 * π := by positivity
  have hper : Function.Periodic (circlePt e) (2 * π) := circlePt_add_two_pi e
  refine ⟨toIocMod hp a θ, toIocMod_mem_Ioc hp a θ, ?_⟩
  rw [← self_sub_toIocDiv_zsmul, hper.sub_zsmul_eq, hθ]

/-- An arc depends only on its two endpoints. -/
theorem arcLen_eq_of_circlePt_eq (e : V ≃ₗ[ℝ] ℂ) {α β s φ : ℝ} (hα : circlePt e α = circlePt e s)
    (hβ : circlePt e β = circlePt e φ) (hαβ : α < β) (hβα : β < α + 2 * π) (hsφ : s < φ)
    (hφs : φ < s + 2 * π) : arcLen e α β = arcLen e s φ := by
  have hp : 0 < 2 * π := by positivity
  have hper : Function.Periodic (circlePt e) (2 * π) := circlePt_add_two_pi e
  have hr := toIcoMod_mem_Ico hp s α
  have hr' : circlePt e (toIcoMod hp s α) = circlePt e s := by
    rw [← self_sub_toIcoDiv_zsmul, hper.sub_zsmul_eq, hα]
  have hrs : toIcoMod hp s α = s := circlePt_injOn e s hr ⟨le_rfl, by linarith⟩ hr'
  have h0 := self_sub_toIcoDiv_zsmul hp s α
  have hαk : α = s + toIcoDiv hp s α • (2 * π) := by linarith
  have hβ' : β - toIcoDiv hp s α • (2 * π) = φ := by
    apply circlePt_injOn e s ⟨by linarith, by linarith⟩ ⟨hsφ.le, hφs⟩
    rw [hper.sub_zsmul_eq, hβ]
  have hβk : β = φ + toIcoDiv hp s α • (2 * π) := by linarith
  rw [hαk, hβk]
  exact arcLen_add_period e (hper.zsmul (toIcoDiv hp s α)) s φ

open Classical in
/-- One new point near a given one keeps a nondegenerate set nondegenerate. -/
theorem nondegIn_insert (e : V ≃ₗ[ℝ] ℂ) {Q : Finset V} (hQ : ∀ q ∈ Q, ‖q‖ = 1) (hN : NondegIn e Q)
    (θx : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : V, ‖y‖ = 1 ∧ ‖y - circlePt e θx‖ < δ ∧ y ∉ Q ∧ NondegIn e (insert y Q) := by
  classical
  have hper : Function.Periodic (circlePt e) (2 * π) := circlePt_add_two_pi e
  -- an angle of every point of `Q` in `(θx, θx + 2π]`
  have hang : ∀ q : V, ∃ φ : ℝ, q ∈ Q → φ ∈ Ioc θx (θx + 2 * π) ∧ circlePt e φ = q := by
    intro q
    by_cases hq : q ∈ Q
    · obtain ⟨φ, hφ, hφq⟩ := exists_angle_Ioc e (hQ q hq) θx
      exact ⟨φ, fun _ => ⟨hφ, hφq⟩⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose φ hφ using hang
  -- a right neighbourhood of `θx` before all these angles
  have hcont : Continuous (circlePt e) := (lipschitz_circlePt e).choose_spec.continuous
  have hev : ∀ᶠ s in nhds θx, (∀ q ∈ Q, s < φ q) ∧ ‖circlePt e s - circlePt e θx‖ < δ := by
    refine Filter.Eventually.and ((Filter.eventually_all_finset Q).mpr fun q hq =>
      eventually_lt_nhds (hφ q hq).1.1) ?_
    have := (hcont.tendsto θx).eventually (Metric.ball_mem_nhds (circlePt e θx) hδ)
    simpa [Metric.mem_ball, dist_eq_norm] using this
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.mp hev
  set S := Ioo θx (θx + ε) with hS
  have hSprop : ∀ s ∈ S, (∀ q ∈ Q, s < φ q) ∧ ‖circlePt e s - circlePt e θx‖ < δ := by
    intro s hs
    apply hεs
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  -- the forbidden values are hit finitely often
  set F : Set ℝ := {bigLambda V, perimeter e / 2, perimeter e - bigLambda V} with hF
  have hFfin : F.Finite := by simp [hF]
  have hbad : ∀ f : ℝ → ℝ, InjOn f S → {s ∈ S | f s ∈ F}.Finite := by
    intro f hf
    apply Set.Finite.of_finite_image _ (hf.mono (Set.sep_subset _ _))
    exact hFfin.subset (by rintro _ ⟨s, hs, rfl⟩; exact hs.2)
  have hinj1 : ∀ q ∈ Q, InjOn (fun s => arcLen e s (φ q)) S := by
    intro q hq
    apply StrictAntiOn.injOn
    intro s1 hs1 s2 hs2 h12
    have hq2 := (hSprop s2 hs2).1 q hq
    have h1 := arcLen_add e h12.le hq2.le
    have h2 := arcLen_pos e h12 (by linarith [(hφ q hq).1.2, hs1.1])
    simp only
    linarith
  have hinj2 : ∀ q ∈ Q, InjOn (fun s => arcLen e (φ q - 2 * π) s) S := by
    intro q hq
    apply StrictMonoOn.injOn
    intro s1 hs1 s2 hs2 h12
    have hq2 := (hSprop s2 hs2).1 q hq
    exact arcLen_lt_arcLen e (by linarith [(hφ q hq).1.2, hs1.1]) h12
      (by linarith [(hφ q hq).1.2, hs1.1])
  set B : Set ℝ := ⋃ q ∈ (Q : Set V),
    ({s ∈ S | arcLen e s (φ q) ∈ F} ∪ {s ∈ S | arcLen e (φ q - 2 * π) s ∈ F}) with hB
  have hBfin : B.Finite := Set.Finite.biUnion Q.finite_toSet fun q hq =>
    (hbad _ (hinj1 q hq)).union (hbad _ (hinj2 q hq))
  obtain ⟨s, hsS, hsB⟩ := ((Set.Ioo_infinite (by linarith : θx < θx + ε)).sdiff hBfin).nonempty
  have hsQ := (hSprop s hsS).1
  have hgood1 : ∀ q ∈ Q, arcLen e s (φ q) ∉ F := fun q hq h =>
    hsB (Set.mem_biUnion (Finset.mem_coe.mpr hq) (Or.inl ⟨hsS, h⟩))
  have hgood2 : ∀ q ∈ Q, arcLen e (φ q - 2 * π) s ∉ F := fun q hq h =>
    hsB (Set.mem_biUnion (Finset.mem_coe.mpr hq) (Or.inr ⟨hsS, h⟩))
  have key : ∀ v, v ∉ F → v ≠ bigLambda V ∧ v ≠ perimeter e / 2 ∧ v ≠ perimeter e - bigLambda V := by
    intro v hv
    simp only [hF, mem_insert_iff, mem_singleton_iff, not_or] at hv
    exact hv
  refine ⟨circlePt e s, norm_circlePt e s, (hSprop s hsS).2, ?_, ?_⟩
  · intro hmem
    have hq := (hφ _ hmem).2
    have := circlePt_injOn e s ⟨le_rfl, by linarith [pi_pos]⟩
      ⟨(hsQ _ hmem).le, by linarith [(hφ _ hmem).1.2, hsS.1]⟩ hq.symm
    linarith [hsQ _ hmem]
  · intro a b hab hba ha hb
    rw [Finset.mem_insert] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exfalso
      rw [← hb] at ha
      have := circlePt_injOn e a ⟨le_rfl, by linarith⟩ ⟨hab.le, hba⟩ ha
      linarith
    · apply key
      rw [arcLen_eq_of_circlePt_eq e ha (hφ _ hb).2.symm hab hba (hsQ _ hb)
        (by linarith [(hφ _ hb).1.2, hsS.1])]
      exact hgood1 _ hb
    · apply key
      have h1 : circlePt e a = circlePt e (φ (circlePt e a) - 2 * π) := by
        rw [hper.sub_eq, (hφ _ ha).2]
      rw [arcLen_eq_of_circlePt_eq e h1 hb hab hba (by linarith [(hφ _ ha).1.2, hsS.1])
        (by linarith [hsQ _ ha])]
      exact hgood2 _ ha
    · exact hN a b hab hba ha hb

open Classical in
/-- Small perturbations of the points of `P` make it nondegenerate. -/
theorem exists_nondeg_perturb (e : V ≃ₗ[ℝ] ℂ) {δ : ℝ} (hδ : 0 < δ) (P : Finset V)
    (hP : ∀ p ∈ P, ‖p‖ = 1) :
    ∃ g : V → V, (∀ p ∈ P, ‖g p‖ = 1) ∧ (∀ p ∈ P, ‖g p - p‖ < δ) ∧ InjOn g P ∧
      NondegIn e (P.image g) := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨id, by simp, by simp, by simp, by intro a b _ _ ha; simp at ha⟩
  | @insert x P0 hx ih =>
    obtain ⟨g0, hg1, hg2, hg3, hg4⟩ := ih (fun p hp => hP p (Finset.mem_insert_of_mem hp))
    have hxu := hP x (Finset.mem_insert_self x P0)
    obtain ⟨θx, -, hθx⟩ := exists_angle e x hxu
    have hQu : ∀ q ∈ P0.image g0, ‖q‖ = 1 := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact hg1 p hp
    obtain ⟨y, hy1, hy2, hy3, hy4⟩ := nondegIn_insert e hQu hg4 θx hδ
    rw [hθx] at hy2
    have hupd : ∀ p ∈ P0, Function.update g0 x y p = g0 p := fun p hp =>
      Function.update_of_ne (fun h => hx (by rw [← h]; exact hp)) _ _
    refine ⟨Function.update g0 x y, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · rw [Function.update_self]; exact hy1
      · rw [hupd p hp]; exact hg1 p hp
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · rw [Function.update_self]; exact hy2
      · rw [hupd p hp]; exact hg2 p hp
    · intro p1 hp1 p2 hp2 h
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hp1 hp2
      rcases hp1 with rfl | hp1 <;> rcases hp2 with rfl | hp2
      · rfl
      · rw [Function.update_self, hupd p2 hp2] at h
        exact absurd (h ▸ Finset.mem_image_of_mem g0 hp2) hy3
      · rw [Function.update_self, hupd p1 hp1] at h
        exact absurd (h ▸ Finset.mem_image_of_mem g0 hp1) hy3
      · rw [hupd p1 hp1, hupd p2 hp2] at h
        exact hg3 hp1 hp2 h
    · rw [Finset.image_insert, Function.update_self, Finset.image_congr (fun p hp => hupd p hp)]
      exact hy4

theorem nondegSet_of_nondegIn (e : V ≃ₗ[ℝ] ℂ) {Q : Finset V} (h : NondegIn e Q) : NondegSet Q := by
  intro e' a b hab hb ha hb'
  obtain ⟨α, β, hαβ, hβ, hpts, hlen⟩ := arc_transfer e e' hab hb
  rw [hlen, perimeter_eq_of e e']
  rcases hpts with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h α β hαβ hβ (by rw [h1]; exact ha) (by rw [h2]; exact hb')
  · exact h α β hαβ hβ (by rw [h1]; exact hb') (by rw [h2]; exact ha)

/-! ## Schedules read on labels -/

/-- Relabel the points of a schedule. -/
def WTree.relabel (f : V → V) : WTree V → WTree V
  | .nil => .nil
  | .node p l r => .node (f p) (l.relabel f) (r.relabel f)

theorem WTree.points_relabel (f : V → V) (T : WTree V) : (T.relabel f).points = T.points.map f := by
  induction T with
  | nil => rfl
  | node p l r hl hr => simp [WTree.relabel, WTree.points, hl, hr]

/-- Moving every point by at most `δ` changes the time of a schedule by at most `2δ` per point. -/
theorem WTree.span_relabel_le (f : V → V) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ (T : WTree V) (x x' : V), (∀ p ∈ T.points, ‖f p - p‖ ≤ δ) → ‖x' - x‖ ≤ δ →
      (T.relabel f).span x' ≤ T.span x + 2 * δ * T.points.length
  | .nil, x, x', _, _ => by simp [WTree.relabel, WTree.span, WTree.points]
  | .node p l r, x, x', hT, hx => by
    have hp : ‖f p - p‖ ≤ δ := hT p (by simp [WTree.points])
    have hl := WTree.span_relabel_le f hδ l p (f p)
      (fun q hq => hT q (by simp [WTree.points, hq])) hp
    have hr := WTree.span_relabel_le f hδ r p (f p)
      (fun q hq => hT q (by simp [WTree.points, hq])) hp
    have h1 : ‖f p - x'‖ ≤ ‖p - x‖ + 2 * δ := by
      calc ‖f p - x'‖ = ‖(f p - p) + (p - x) + (x - x')‖ := by congr 1; abel
        _ ≤ ‖f p - p‖ + ‖p - x‖ + ‖x - x'‖ := norm_add₃_le
        _ ≤ ‖p - x‖ + 2 * δ := by rw [norm_sub_rev x x']; linarith
    have hl0 : (0 : ℝ) ≤ l.points.length := Nat.cast_nonneg _
    have hr0 : (0 : ℝ) ≤ r.points.length := Nat.cast_nonneg _
    have hm : max ((l.relabel f).span (f p)) ((r.relabel f).span (f p)) ≤
        max (l.span p) (r.span p) + 2 * δ * (l.points.length + r.points.length) := by
      have h3 := le_max_left (l.span p) (r.span p)
      have h4 := le_max_right (l.span p) (r.span p)
      have h5 := mul_nonneg hδ hl0
      have h6 := mul_nonneg hδ hr0
      apply max_le <;> nlinarith
    simp only [WTree.relabel, WTree.span, WTree.points, List.length_cons, List.length_append]
    push_cast
    linarith

/-- There are finitely many schedules of at most `k` points of `P`. -/
theorem finite_trees (P : Finset V) (k : ℕ) :
    {T : WTree V | (∀ p ∈ T.points, p ∈ P) ∧ T.points.length ≤ k}.Finite := by
  induction k with
  | zero =>
    refine (Set.finite_singleton (WTree.nil : WTree V)).subset ?_
    rintro T ⟨-, hT⟩
    cases T with
    | nil => rfl
    | node p l r => simp [WTree.points] at hT
  | succ k ih =>
    refine Set.Finite.subset (((P.finite_toSet.prod (ih.prod ih)).image
      (fun x : V × WTree V × WTree V => WTree.node x.1 x.2.1 x.2.2)).insert WTree.nil) ?_
    rintro T ⟨hP, hT⟩
    cases T with
    | nil => exact Set.mem_insert _ _
    | node p l r =>
      simp only [WTree.points, List.length_cons, List.length_append] at hT
      refine Set.mem_insert_of_mem _ ⟨(p, l, r), ⟨hP p (by simp [WTree.points]),
        ⟨fun q hq => hP q (by simp [WTree.points, hq]), show l.points.length ≤ k by omega⟩,
        ⟨fun q hq => hP q (by simp [WTree.points, hq]), show r.points.length ≤ k by omega⟩⟩, rfl⟩

/-- A list of at most `n` elements that has exactly the elements of a set of `n` elements has no repetitions. -/
theorem nodup_of_mem_iff_length_le {l : List V} {P : Finset V} {n : ℕ} (h : ∀ p, p ∈ l ↔ p ∈ P)
    (hl : l.length ≤ n) (hc : P.card = n) : l.Nodup := by
  classical
  have h1 : l.toFinset = P := by
    ext p
    simp [h]
  have h2 : l.dedup.length = n := by rw [← List.card_toFinset, h1, hc]
  have h3 : l.dedup = l :=
    (List.dedup_sublist l).eq_of_length (by have := (List.dedup_sublist l).length_le; omega)
  rw [← h3]
  exact List.nodup_dedup l

/-- The limit argument. -/
theorem schedule_of_nondeg (hdim : Module.finrank ℝ V = 2) (n : ℕ)
    (H : ∀ Q : Finset V, (∀ q ∈ Q, ‖q‖ = 1) → Q.card = n → NondegSet Q →
      ∃ T : WTree V, (∀ p, p ∈ T.points ↔ p ∈ Q) ∧ T.points.Nodup ∧ T.span 0 ≤ 1 + bigLambda V)
    (P : Finset V) (hP : ∀ p ∈ P, ‖p‖ = 1) (hcard : P.card = n) :
    ∃ T : WTree V, (∀ p, p ∈ T.points ↔ p ∈ P) ∧ T.points.Nodup ∧ T.span 0 ≤ 1 + bigLambda V := by
  classical
  let e : V ≃ₗ[ℝ] ℂ := LinearEquiv.ofFinrankEq V ℂ (by rw [hdim, Complex.finrank_real_complex])
  -- for every `m`, a schedule of the points of `P` within `1 + Λ + 2n / (m + 1)`
  have hm : ∀ m : ℕ, ∃ τ : WTree V, (∀ p, p ∈ τ.points ↔ p ∈ P) ∧ τ.points.length ≤ n ∧
      τ.span 0 ≤ 1 + bigLambda V + 2 * (1 / ((m : ℝ) + 1)) * n := by
    intro m
    have hδ : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨g, hg1, hg2, hg3, hg4⟩ := exists_nondeg_perturb e hδ P hP
    have hmemQ : ∀ q ∈ P.image g, ∃ p ∈ (P : Set V), g p = q := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨p, hp, rfl⟩
    have hQu : ∀ q ∈ P.image g, ‖q‖ = 1 := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact hg1 p hp
    have hQc : (P.image g).card = n := by rw [Finset.card_image_of_injOn hg3, hcard]
    obtain ⟨T, hT1, hT2, hT3⟩ := H (P.image g) hQu hQc (nondegSet_of_nondegIn e hg4)
    have hTlen : T.points.length = n := by
      rw [← List.toFinset_card_of_nodup hT2, ← hQc]
      congr 1
      ext q
      simp [hT1]
    refine ⟨T.relabel (Function.invFunOn g P), ?_, ?_, ?_⟩
    · intro p
      rw [WTree.points_relabel, List.mem_map]
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact Function.invFunOn_mem (hmemQ q ((hT1 q).mp hq))
      · intro hp
        refine ⟨g p, (hT1 _).mpr (Finset.mem_image_of_mem g hp), ?_⟩
        exact hg3 (Function.invFunOn_mem ⟨p, hp, rfl⟩) hp (Function.invFunOn_eq ⟨p, hp, rfl⟩)
    · rw [WTree.points_relabel, List.length_map, hTlen]
    · have hT : ∀ q ∈ T.points, ‖Function.invFunOn g P q - q‖ ≤ 1 / ((m : ℝ) + 1) := by
        intro q hq
        have hq' := hmemQ q ((hT1 q).mp hq)
        have h2 := hg2 _ (Function.invFunOn_mem hq')
        rw [Function.invFunOn_eq hq', norm_sub_rev] at h2
        exact h2.le
      have := WTree.span_relabel_le (Function.invFunOn g P) hδ.le T 0 0 hT (by rw [sub_self, norm_zero]; exact hδ.le)
      rw [hTlen] at this
      linarith
  -- one of the finitely many schedules on the labels is within `1 + Λ`
  set A : Set (WTree V) := {τ | (∀ p, p ∈ τ.points ↔ p ∈ P) ∧ τ.points.length ≤ n} with hA
  have hAfin : A.Finite :=
    (finite_trees P n).subset fun τ hτ => ⟨fun p hp => (hτ.1 p).mp hp, hτ.2⟩
  obtain ⟨τ0, h0⟩ := hm 0
  obtain ⟨τ, hτA, hτmin⟩ :=
    Set.exists_min_image A (fun τ => τ.span 0) hAfin ⟨τ0, h0.1, h0.2.1⟩
  refine ⟨τ, hτA.1, nodup_of_mem_iff_length_le hτA.1 hτA.2 hcard, ?_⟩
  apply le_of_forall_pos_lt_add
  intro ε hε
  have hn : (0 : ℝ) < 2 * n + 1 := by positivity
  obtain ⟨m, hm'⟩ := exists_nat_one_div_lt (div_pos hε hn)
  obtain ⟨τm, h1, h2, h3⟩ := hm m
  have hle : τ.span 0 ≤ τm.span 0 := hτmin τm ⟨h1, h2⟩
  have hd : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
  have hsmall : 2 * (1 / ((m : ℝ) + 1)) * n < ε := by
    calc 2 * (1 / ((m : ℝ) + 1)) * n ≤ (2 * n + 1) * (1 / ((m : ℝ) + 1)) := by nlinarith
      _ < (2 * n + 1) * (ε / (2 * n + 1)) := mul_lt_mul_of_pos_left hm' hn
      _ = ε := by field_simp
  linarith

end FreezeTag
