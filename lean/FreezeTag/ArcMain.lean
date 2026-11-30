import FreezeTag.ArcGeom
import FreezeTag.Arc3
import FreezeTag.Arc4
import FreezeTag.Arc5
import FreezeTag.Arc6
import FreezeTag.Arc7
import FreezeTag.Arc8

/-!
# The boundary form for at most eight points

For `3 ≤ |P| ≤ 8` the kernel-checked arc searches (`Arc3` ... `Arc8`) show that some point has both sides served
in the arc sense, and Lemmas W2a, W3a and W4 turn that into a schedule. One, two or no points are immediate.
The hypothesis `hg1` (`g1 ≥ 0`, that is `2 + β ≤ Λ`) is Proposition G, proved separately.
-/

open Real

set_option linter.unusedSectionVars false

noncomputable section

namespace FreezeTag

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- `BadSide` reads the offsets only at indices at most `n`. -/
theorem badSide_congr {n : ℕ} {o o' : ℕ → ℝ} {d lam L : ℝ} {closed : Bool}
    (h : ∀ s, s ≤ n → o s = o' s) (hb : Arc.BadSide n o d lam L closed) :
    Arc.BadSide n o' d lam L closed := by
  obtain ⟨a, b, ha, hab, hbn, h1, h2, h3, h4, hne, hsp⟩ := hb
  have hst : Arc.splitStart a ≤ b := Arc.splitStart_le hab
  refine ⟨a, b, ha, hab, hbn, ?_, ?_, ?_, ?_, hne, ?_⟩
  · rwa [← h (a - 1) (by omega)]
  · rwa [← h a (by omega)]
  · rwa [← h b (by omega)]
  · intro hb2
    rw [← h (b + 1) (by omega)]
    exact h4 hb2
  · intro k hk1 hk2
    rw [← h k (by omega), ← h b (by omega), ← h (Arc.splitStart a) (by omega)]
    exact hsp k hk1 hk2

/-- A point of `sideA` is a point `circlePt e (φ s)`. -/
theorem exists_of_mem_sideA {e : V ≃ₗ[ℝ] ℂ} {φ0 : ℝ} {φ : ℕ → ℝ} {n : ℕ} {q : V}
    (h : q ∈ sideA e φ0 φ n) : ∃ s, circlePt e (φ s) = q := by
  unfold sideA at h
  obtain ⟨s, -, hs⟩ := List.mem_map.mp h
  exact ⟨s, hs⟩

/-- A point of `sideC` is a point `circlePt e (φ s)`. -/
theorem exists_of_mem_sideC {e : V ≃ₗ[ℝ] ℂ} {φ0 : ℝ} {φ : ℕ → ℝ} {n : ℕ} {closed : Bool} {q : V}
    (h : q ∈ sideC e φ0 φ n closed) : ∃ s, circlePt e (φ s) = q := by
  unfold sideC at h
  obtain ⟨s, -, hs⟩ := List.mem_map.mp h
  exact ⟨s, hs⟩

/-- The boundary form for `|P| ≤ 2`: explicit schedules. -/
theorem boundary_form_le_two (hdim : Module.finrank ℝ V = 2) (P : Finset V) (hP : ∀ p ∈ P, ‖p‖ = 1)
    (hcard : P.card ≤ 2) :
    ∃ T : WTree V, (∀ p, p ∈ T.points ↔ p ∈ P) ∧ T.span 0 ≤ 1 + bigLambda V := by
  classical
  have hΛ2 : 2 ≤ bigLambda V := two_le_bigLambda hdim
  obtain h | h | h : P.card = 0 ∨ P.card = 1 ∨ P.card = 2 := by omega
  · rw [Finset.card_eq_zero] at h
    subst h
    refine ⟨.nil, fun p => by simp [WTree.points], ?_⟩
    show (0 : ℝ) ≤ 1 + bigLambda V
    linarith
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
    have ha : ‖a‖ = 1 := hP a (Finset.mem_singleton_self a)
    refine ⟨.node a .nil .nil, fun p => by simp [WTree.points], ?_⟩
    show ‖a - 0‖ + max (0 : ℝ) 0 ≤ 1 + bigLambda V
    rw [sub_zero, ha, max_self]
    linarith
  · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.mp h
    have ha : ‖a‖ = 1 := hP a (by simp)
    have hb : ‖b‖ = 1 := hP b (by simp)
    refine ⟨.node a (.node b .nil .nil) .nil, fun p => by simp [WTree.points], ?_⟩
    show ‖a - 0‖ + max (‖b - a‖ + max (0 : ℝ) 0) 0 ≤ 1 + bigLambda V
    rw [sub_zero, ha, max_self, add_zero, max_eq_left (norm_nonneg _)]
    linarith [norm_sub_le b a]

/-- Some point has both sides served, given the refutation of the arc search with parameters `Pa` (a
configuration `θ` of `Pa.n` points with gap 0 a largest gap). -/
theorem served_of_refute (Pa : Arc.Params) (hn3 : 3 ≤ Pa.n) (hgl : Pa.g1Low = 0)
    (hbh : Pa.betaHigh = 40000) (hll : Pa.lamLow = 28284) (hlh : Pa.lamHigh = 40000)
    (href : ∀ x : ℕ → ℝ, Lin.InBox (Arc.ub Pa) x → Lin.AllHold (Arc.base Pa) x →
      (∀ j < Pa.n, ∃ o ∈ Arc.badSides Pa j, Lin.AllHold o x) → False)
    (hdim : Module.finrank ℝ V = 2)
    (hGolab : ∀ e : V ≃ₗ[ℝ] ℂ, 6 ≤ perimeter e ∧ perimeter e ≤ 8)
    (hJames : √2 ≤ jamesConst V)
    (hg1 : ∀ e : V ≃ₗ[ℝ] ℂ, 2 + (perimeter e / 2 - bigLambda V) ≤ bigLambda V)
    (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) (hθ : StrictMono θ) (hper : ∀ k, θ (k + Pa.n) = θ k + 2 * π)
    (hmax : ∀ k < Pa.n, arcLen e (θ k) (θ (k + 1)) ≤ arcLen e (θ 0) (θ 1)) :
    ∃ i < Pa.n, SideServed (bigLambda V) (circlePt e (θ i))
        (sideA e (θ i) (fun s => θ (i + s)) Pa.n) (sideC e (θ i) (fun s => θ (i + s)) Pa.n true) ∧
      SideServed (bigLambda V) (circlePt e (θ i))
        (sideA (e.trans conjL) (-θ i) (fun s => 2 * π - θ (i + Pa.n - s)) Pa.n)
        (sideC (e.trans conjL) (-θ i) (fun s => 2 * π - θ (i + Pa.n - s)) Pa.n false) := by
  have hn0 : 0 < Pa.n := by omega
  -- the arc point: gaps, then `β = L - Λ`
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun k => arcLen e (θ k) (θ (k + 1)) := ⟨_, rfl⟩
  have hgk : ∀ k, g k = arcLen e (θ k) (θ (k + 1)) := fun k => by rw [hg]
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℝ, x = fun k => if k = Pa.n then perimeter e / 2 - bigLambda V else g k :=
    ⟨_, rfl⟩
  have hxg : ∀ k < Pa.n, x k = g k := fun k hk => by simp [hx, hk.ne]
  have hxn : x Pa.n = perimeter e / 2 - bigLambda V := by simp [hx]
  have hccw : ∀ i s, Arc.offCcw Pa.n x i s = Arc.offCcw Pa.n g i s := by
    intro i s
    unfold Arc.offCcw
    exact Finset.sum_congr rfl (fun l _ => hxg _ (Nat.mod_lt _ hn0))
  have hcw : ∀ i s, Arc.offCw Pa.n x i s = Arc.offCw Pa.n g i s := by
    intro i s
    unfold Arc.offCw
    exact Finset.sum_congr rfl (fun l _ => hxg _ (Nat.mod_lt _ hn0))
  have hsum : ∑ k ∈ Finset.range Pa.n, g k = perimeter e := by
    have h1 := arcLen_eq_offCcw e (by omega : 1 ≤ Pa.n) hθ hper hn0 Pa.n
    rw [hper 0, arcLen_full, ← hg] at h1
    rw [h1]
    unfold Arc.offCcw
    refine Finset.sum_congr rfl (fun l hl => ?_)
    rw [zero_add, Nat.mod_eq_of_lt (Finset.mem_range.mp hl)]
  -- the base hypotheses
  have hΛL : bigLambda V ≤ perimeter e / 2 := bigLambda_le_half_perimeter e
  have hΛ2 : 2 ≤ bigLambda V := two_le_bigLambda hdim
  have hΛs : 2 * √2 ≤ bigLambda V := two_sqrt_two_le_bigLambda hdim hJames
  have hΛ4 : bigLambda V ≤ 4 := bigLambda_le_four
  have hG := hGolab e
  have hg1e := hg1 e
  have hsqrt : (14142 / 10000 : ℝ) ≤ √2 := by
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have h0 := Real.sqrt_nonneg 2
    nlinarith
  have hhalf : Arc.halfLen Pa.n x = perimeter e / 2 := by
    unfold Arc.halfLen
    rw [Finset.sum_congr rfl (fun k hk => hxg k (Finset.mem_range.mp hk)), hsum]
  have hlam : Arc.lamOf Pa.n x = bigLambda V := by
    unfold Arc.lamOf
    rw [hhalf, hxn]
    ring
  have hpos : ∀ k < Pa.n, 0 < x k := by
    intro k hk
    rw [hxg k hk, hgk]
    exact arcLen_pos e (hθ (by omega)) (by rw [← hper k]; exact hθ (by omega))
  have hbase : Lin.AllHold (Arc.base Pa) x := by
    apply Arc.base_holds Pa x hpos
    · rw [hhalf]; linarith [hG.1]
    · rw [hhalf]; linarith [hG.2]
    · rw [hxn]; linarith
    · rw [hxn, hbh]; push_cast; linarith [hG.2]
    · rw [hlam, hll]; push_cast; linarith
    · rw [hlam, hlh]; push_cast; linarith
    · rw [hlam, hxn, hgl]; push_cast; linarith
    · intro k hk
      rw [hxg k hk, hxg 0 hn0, hgk, hgk]
      exact hmax k hk
  have hbox : Lin.InBox (Arc.ub Pa) x :=
    Arc.inBox Pa x hpos (by rw [hhalf]; linarith [hG.2]) (by rw [hxn]; linarith) (by rw [hxn]; linarith [hG.2])
  -- configuration points
  by_contra hno
  refine href x hbox hbase (fun i hi => ?_)
  by_cases hbc : Arc.BadSide Pa.n (Arc.offCcw Pa.n x i) (x i) (Arc.lamOf Pa.n x) (Arc.halfLen Pa.n x) true
  · exact Arc.badSides_of_ccw Pa x hi hbc
  by_cases hbw : Arc.BadSide Pa.n (Arc.offCw Pa.n x i) (x ((i + Pa.n - 1) % Pa.n)) (Arc.lamOf Pa.n x)
      (Arc.halfLen Pa.n x) false
  · exact Arc.badSides_of_cw Pa x hi hbw
  exfalso
  apply hno
  rw [hlam, hhalf] at hbc hbw
  -- the counterclockwise side of `i`
  have hoccw : ∀ s, Arc.offCcw Pa.n x i s = arcLen e (θ i) (θ (i + s)) := by
    intro s
    rw [hccw, arcLen_eq_offCcw e (by omega) hθ hper hi s, ← hg]
  have hnotc : ¬ Arc.BadSide Pa.n (fun s => arcLen e (θ i) (θ (i + s))) (arcLen e (θ i) (θ (i + 1)))
      (bigLambda V) (perimeter e / 2) true := by
    intro hb
    apply hbc
    have hd : x i = arcLen e (θ i) (θ (i + 1)) := by rw [hxg i hi, hgk]
    rw [hd]
    exact badSide_congr (o := fun s => arcLen e (θ i) (θ (i + s))) (fun s _ => (hoccw s).symm) hb
  -- the clockwise side of `i`
  have hocw : ∀ s, s ≤ Pa.n →
      Arc.offCw Pa.n x i s = arcLen (e.trans conjL) (-θ i) (2 * π - θ (i + Pa.n - s)) := by
    intro s hs
    rw [hcw, arcLen_conj_eq_offCw e (by omega) hθ hper hi hs, ← hg]
  have hnotw : ¬ Arc.BadSide Pa.n (fun s => arcLen (e.trans conjL) (-θ i) (2 * π - θ (i + Pa.n - s)))
      (arcLen (e.trans conjL) (-θ i) (2 * π - θ (i + Pa.n - 1))) (bigLambda V)
      (perimeter (e.trans conjL) / 2) false := by
    intro hb
    apply hbw
    have hd : x ((i + Pa.n - 1) % Pa.n) = arcLen (e.trans conjL) (-θ i) (2 * π - θ (i + Pa.n - 1)) := by
      rw [← hocw 1 (by omega)]
      unfold Arc.offCw
      rw [Finset.sum_range_one, zero_add, Nat.mod_eq_of_lt (by omega : 1 < Pa.n)]
    rw [hd, ← perimeter_conj e]
    exact badSide_congr (o := fun s => arcLen (e.trans conjL) (-θ i) (2 * π - θ (i + Pa.n - s)))
      (fun s hs => (hocw s hs).symm) hb
  -- both sides are served
  have hs1 := sideServed_of_not_bad e (n := Pa.n) (φ0 := θ i) (φ := fun s => θ (i + s))
    (fun s t _ hst _ => hθ (by omega)) (fun s hs _ => hθ (by omega))
    (fun s _ hs => by rw [← hper i]; exact hθ (by omega)) true (hg1 e) hnotc
  have hs2 := sideServed_of_not_bad (e.trans conjL) (n := Pa.n) (φ0 := -θ i)
    (φ := fun s => 2 * π - θ (i + Pa.n - s))
    (fun s t _ hst ht => by
      show 2 * π - θ (i + Pa.n - s) < 2 * π - θ (i + Pa.n - t)
      have := hθ (show i + Pa.n - t < i + Pa.n - s by omega)
      linarith)
    (fun s hs _ => by
      show -θ i < 2 * π - θ (i + Pa.n - s)
      have := hθ (show i + Pa.n - s < i + Pa.n by omega)
      rw [hper i] at this
      linarith)
    (fun s _ hs => by
      show 2 * π - θ (i + Pa.n - s) < -θ i + 2 * π
      have := hθ (show i < i + Pa.n - s by omega)
      linarith)
    false (hg1 _) hnotw
  rw [circlePt_conj, neg_neg] at hs2
  exact ⟨i, hi, hs1, hs2⟩

/-- The boundary form for `|P| = n ≥ 3`, given the refutation of the arc search with parameters `Pa`
(`n` points, `g1 ≥ 0`, `β ≤ 4`, `2.8284 ≤ Λ ≤ 4`). -/
theorem boundary_form_of_refute (Pa : Arc.Params) (hn3 : 3 ≤ Pa.n) (hgl : Pa.g1Low = 0)
    (hbh : Pa.betaHigh = 40000) (hll : Pa.lamLow = 28284) (hlh : Pa.lamHigh = 40000)
    (href : ∀ x : ℕ → ℝ, Lin.InBox (Arc.ub Pa) x → Lin.AllHold (Arc.base Pa) x →
      (∀ j < Pa.n, ∃ o ∈ Arc.badSides Pa j, Lin.AllHold o x) → False)
    (hdim : Module.finrank ℝ V = 2)
    (hGolab : ∀ e : V ≃ₗ[ℝ] ℂ, 6 ≤ perimeter e ∧ perimeter e ≤ 8)
    (hJames : √2 ≤ jamesConst V)
    (hg1 : ∀ e : V ≃ₗ[ℝ] ℂ, 2 + (perimeter e / 2 - bigLambda V) ≤ bigLambda V)
    (P : Finset V) (hP : ∀ p ∈ P, ‖p‖ = 1) (hcard : P.card = Pa.n) :
    ∃ T : WTree V, (∀ p, p ∈ T.points ↔ p ∈ P) ∧ T.span 0 ≤ 1 + bigLambda V := by
  have hn0 : 0 < Pa.n := by omega
  obtain ⟨e, θ, hθ, hper, hmem, hmax⟩ := exists_config hdim P hP hcard (by omega)
  obtain ⟨i, hi, hs1, hs2⟩ := served_of_refute Pa hn3 hgl hbh hll hlh href hdim hGolab hJames hg1 e θ hθ hper hmax
  have hΛL : bigLambda V ≤ perimeter e / 2 := bigLambda_le_half_perimeter e
  have hcfg : ∀ m, circlePt e (θ m) ∈ P := by
    have key : ∀ q k, circlePt e (θ (k + Pa.n * q)) = circlePt e (θ k) := by
      intro q k
      induction q with
      | zero => simp
      | succ q ih => rw [show k + Pa.n * (q + 1) = (k + Pa.n * q) + Pa.n by ring, hper, circlePt_add_two_pi, ih]
    intro m
    rw [← Nat.mod_add_div m Pa.n, key]
    exact (hmem _).mpr ⟨m % Pa.n, Nat.mod_lt _ hn0, rfl⟩
  have hcwpt : ∀ t : ℝ, circlePt (e.trans conjL) (2 * π - t) = circlePt e t := by
    intro t
    rw [circlePt_conj, ← circlePt_add_two_pi e (-(2 * π - t))]
    congr 1
    ring
  -- some point has no bad side, else the arc search is contradicted
  obtain ⟨T, hT, hspan⟩ := exists_tree_of_served (norm_circlePt e (θ i)) hs1 hs2
  refine ⟨T, fun q => ?_, hspan⟩
  rw [hT]
  constructor
  · rintro (rfl | h | h | h | h)
    · exact hcfg i
    · obtain ⟨s, rfl⟩ := exists_of_mem_sideA h
      exact hcfg (i + s)
    · obtain ⟨s, rfl⟩ := exists_of_mem_sideC h
      exact hcfg (i + s)
    · obtain ⟨s, rfl⟩ := exists_of_mem_sideA h
      have := hcfg (i + Pa.n - s)
      rw [← hcwpt] at this
      exact this
    · obtain ⟨s, rfl⟩ := exists_of_mem_sideC h
      have := hcfg (i + Pa.n - s)
      rw [← hcwpt] at this
      exact this
  · intro hq
    obtain ⟨k, hk, rfl⟩ := (hmem _).mp hq
    by_cases hki : k = i
    · subst hki
      exact Or.inl rfl
    · exact Or.inr (mem_sides e (by omega) hθ hper hi hk hki hΛL)

/-- The boundary form for `|P| ≤ 8` with the eight-point arc refutation (the statement of `Arc.Arc8_refute`) as a
hypothesis. -/
theorem boundary_form_le_eight_of_arc8
    (href8 : ∀ x : ℕ → ℝ, Lin.InBox (Arc.ub Arc.Arc8P) x → Lin.AllHold (Arc.base Arc.Arc8P) x →
      (∀ j < 8, ∃ o ∈ Arc.badSides Arc.Arc8P j, Lin.AllHold o x) → False)
    (hdim : Module.finrank ℝ V = 2)
    (hGolab : ∀ e : V ≃ₗ[ℝ] ℂ, 6 ≤ perimeter e ∧ perimeter e ≤ 8)
    (hJames : √2 ≤ jamesConst V)
    (hg1 : ∀ e : V ≃ₗ[ℝ] ℂ, 2 + (perimeter e / 2 - bigLambda V) ≤ bigLambda V)
    (P : Finset V) (hP : ∀ p ∈ P, ‖p‖ = 1) (hcard : P.card ≤ 8) :
    ∃ T : WTree V, (∀ p, p ∈ T.points ↔ p ∈ P) ∧ T.span 0 ≤ 1 + bigLambda V := by
  obtain h | h | h | h | h | h | h : P.card ≤ 2 ∨ P.card = 3 ∨ P.card = 4 ∨ P.card = 5 ∨ P.card = 6 ∨
      P.card = 7 ∨ P.card = 8 := by omega
  · exact boundary_form_le_two hdim P hP h
  · exact boundary_form_of_refute Arc.Arc3P (by decide) rfl rfl rfl rfl Arc.Arc3_refute hdim hGolab hJames hg1
      P hP h
  · exact boundary_form_of_refute Arc.Arc4P (by decide) rfl rfl rfl rfl Arc.Arc4_refute hdim hGolab hJames hg1
      P hP h
  · exact boundary_form_of_refute Arc.Arc5P (by decide) rfl rfl rfl rfl Arc.Arc5_refute hdim hGolab hJames hg1
      P hP h
  · exact boundary_form_of_refute Arc.Arc6P (by decide) rfl rfl rfl rfl Arc.Arc6_refute hdim hGolab hJames hg1
      P hP h
  · exact boundary_form_of_refute Arc.Arc7P (by decide) rfl rfl rfl rfl Arc.Arc7_refute hdim hGolab hJames hg1
      P hP h
  · exact boundary_form_of_refute Arc.Arc8P (by decide) rfl rfl rfl rfl href8 hdim hGolab hJames hg1 P hP h

/-- The boundary form for `|P| ≤ 8`, given Gołąb's theorem, the James constant bound and `g1 ≥ 0`. -/
theorem boundary_form_le_eight (hdim : Module.finrank ℝ V = 2)
    (hGolab : ∀ e : V ≃ₗ[ℝ] ℂ, 6 ≤ perimeter e ∧ perimeter e ≤ 8)
    (hJames : √2 ≤ jamesConst V)
    (hg1 : ∀ e : V ≃ₗ[ℝ] ℂ, 2 + (perimeter e / 2 - bigLambda V) ≤ bigLambda V)
    (P : Finset V) (hP : ∀ p ∈ P, ‖p‖ = 1) (hcard : P.card ≤ 8) :
    ∃ T : WTree V, (∀ p, p ∈ T.points ↔ p ∈ P) ∧ T.span 0 ≤ 1 + bigLambda V :=

  boundary_form_le_eight_of_arc8 Arc.Arc8_refute hdim hGolab hJames hg1 P hP hcard

end FreezeTag
