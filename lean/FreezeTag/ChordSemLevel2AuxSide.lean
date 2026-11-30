import FreezeTag.ChordSem
import FreezeTag.ChordSemLevel2AuxComb

/-!
# Level 2, counts: `belowCount` of the true side structure

`below_spec`: for either side of point `j`, `belowCount` of the true `(side, r, m)` is the number `b` of points
after `j` at angle below `θ j + π`, so `θ (j + b) < θ j + π < θ (j + b + 1)` (nondegeneracy excludes equality).
-/

open Real Set

set_option linter.unusedSectionVars false

noncomputable section

namespace FreezeTag

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

namespace Chord

namespace L2

theorem countP_add_of {l : List ℕ} {p q r : ℕ → Bool}
    (h : ∀ x ∈ l, (if p x then 1 else 0) + (if q x then 1 else 0) = (if r x then 1 else 0)) :
    l.countP p + l.countP q = l.countP r := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.countP_cons, List.countP_cons, List.countP_cons]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    omega

theorem perm_rev8 : ((List.range 8).map (· + 1)).map (9 - ·) |>.Perm ((List.range 8).map (· + 1)) := by
  decide

/-- The clockwise offset through the reflected parametrization. -/
theorem arcLen_cw (e : V ≃ₗ[ℝ] ℂ) {a b : ℝ} (hab : b ≤ a + 2 * π) :
    arcLen (e.trans conjL) (-a) (2 * π - b) = arcLen e b (a + 2 * π) := by
  rw [arcLen_conj e (by linarith), neg_neg, neg_sub, ← arcLen_add_two_pi e (b - 2 * π) a, sub_add_cancel]

theorem length_sideA (e : V ≃ₗ[ℝ] ℂ) (φ0 : ℝ) (φ : ℕ → ℝ) (n : ℕ) :
    (sideA e φ0 φ n).length =
      ((List.range (n - 1)).map (· + 1)).countP (fun s => decide (arcLen e φ0 (φ s) ≤ bigLambda V)) := by
  unfold sideA
  rw [List.length_map, List.countP_eq_length_filter]

theorem length_sideC (e : V ≃ₗ[ℝ] ℂ) (φ0 : ℝ) (φ : ℕ → ℝ) (n : ℕ) (closed : Bool) :
    (sideC e φ0 φ n closed).length =
      ((List.range (n - 1)).map (· + 1)).countP (fun s => decide (bigLambda V < arcLen e φ0 (φ s) ∧
        (if closed then arcLen e φ0 (φ s) ≤ perimeter e / 2 else arcLen e φ0 (φ s) < perimeter e / 2))) := by
  unfold sideC
  rw [List.length_map, List.countP_eq_length_filter]

/-- `belowCount` of the true side structure of either side of point `j`. -/
theorem below_spec (P : Params) (hn : P.n = 9) (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) (hc : Config e P.n θ)
    (hnd : Nondegenerate e P.n θ) (hlam0 : bigLambda V ≤ perimeter e / 2) {s : ℕ} (hs : s < 2) {j : ℕ}
    (hj : j < 9) :
    belowCount P (s, trueR e θ P.n j s, trueM e θ P.n j s) ≤ 8 ∧
      θ (j + belowCount P (s, trueR e θ P.n j s, trueM e θ P.n j s)) < θ j + π ∧
      θ j + π < θ (j + belowCount P (s, trueR e θ P.n j s, trueM e θ P.n j s) + 1) := by
  have hper : ∀ k, θ (k + 9) = θ k + 2 * π := hn ▸ hc.per
  have hθ := hc.mono
  rw [hn] at hnd
  have hne : ∀ t, 1 ≤ t → t ≤ 8 → θ (j + t) ≠ θ j + π := by
    intro t ht1 ht8 h
    have := (hnd j hj t ht1 (by omega)).2.1
    rw [h, arcLen_half] at this
    exact this rfl
  set L := (List.range 8).map (· + 1) with hL
  have hmemL : ∀ t ∈ L, 1 ≤ t ∧ t ≤ 8 := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
    rw [List.mem_range] at hq
    omega
  -- the true count and its property
  set cnt := L.countP (fun t => decide (θ (j + t) < θ j + π)) with hcnt
  have hspec : cnt ≤ 8 ∧ θ (j + cnt) < θ j + π ∧ θ j + π < θ (j + cnt + 1) := by
    set p' : ℕ → Bool := fun q => decide (θ (j + (q + 1)) < θ j + π) with hp'
    have hc' : cnt = (List.range 8).countP p' := by
      rw [hcnt, hL, List.countP_map]
      rfl
    have hdown : ∀ q q', q ≤ q' → p' q' = true → p' q = true := by
      intro q q' hqq h
      simp only [hp', decide_eq_true_eq] at h ⊢
      have := hθ.monotone (show j + (q + 1) ≤ j + (q' + 1) by omega)
      linarith
    have hle : cnt ≤ 8 := by
      rw [hc']
      have := @List.countP_le_length _ p' (List.range 8)
      rwa [List.length_range] at this
    refine ⟨hle, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos cnt with h0 | h0
      · rw [h0, Nat.add_zero]
        linarith [pi_pos]
      · have := of_lt_countP p' hdown 8 (cnt - 1) (by omega)
        simp only [hp', decide_eq_true_eq] at this
        rwa [show j + (cnt - 1 + 1) = j + cnt by omega] at this
    · rcases Nat.lt_or_ge cnt 8 with h8 | h8
      · have hf : p' cnt = false := by
          cases h : p' cnt with
          | false => rfl
          | true => have := lt_countP_of p' hdown 8 cnt h8 h; omega
        simp only [hp', decide_eq_false_iff_not, not_lt] at hf
        have := hne (cnt + 1) (by omega) (by omega)
        rw [← Nat.add_assoc] at hf this
        exact lt_of_le_of_ne hf (Ne.symm this)
      · rw [show j + cnt + 1 = j + 9 by omega, hper]
        linarith [pi_pos]
  suffices h : belowCount P (s, trueR e θ P.n j s, trueM e θ P.n j s) = cnt by
    rw [h]
    exact hspec
  interval_cases s
  · -- counterclockwise side
    simp only [belowCount, trueR, trueM, ↓reduceIte, hn]
    rw [length_sideA, length_sideC, show 9 - 1 = 8 by norm_num, ← hL]
    apply countP_add_of
    intro t ht
    obtain ⟨ht1, ht8⟩ := hmemL t ht
    have h0 : θ j ≤ θ (j + t) := hθ.monotone (by omega)
    have h1 : θ (j + t) < θ j + 3 * π := by
      have := hθ.monotone (show j + t ≤ j + 9 by omega)
      rw [hper] at this
      linarith [pi_pos]
    have hlt := arcLen_lt_half_iff e h0 h1
    have hneL := (hnd j hj t ht1 (by omega)).2.1
    by_cases hA : arcLen e (θ j) (θ (j + t)) ≤ bigLambda V
    · have hB : ¬ (bigLambda V < arcLen e (θ j) (θ (j + t)) ∧ arcLen e (θ j) (θ (j + t)) ≤ perimeter e / 2) :=
        fun h => absurd h.1 (not_lt.mpr hA)
      have hC : θ (j + t) < θ j + π := hlt.mp (lt_of_le_of_ne (hA.trans hlam0) hneL)
      simp [hA, hB, hC]
    · by_cases hC : θ (j + t) < θ j + π
      · have hB : bigLambda V < arcLen e (θ j) (θ (j + t)) ∧ arcLen e (θ j) (θ (j + t)) ≤ perimeter e / 2 :=
          ⟨not_le.mp hA, (hlt.mpr hC).le⟩
        simp [hA, hB, hC]
      · have hB : ¬ (bigLambda V < arcLen e (θ j) (θ (j + t)) ∧
            arcLen e (θ j) (θ (j + t)) ≤ perimeter e / 2) :=
          fun h => hC (hlt.mp (lt_of_le_of_ne h.2 hneL))
        simp [hA, hB, hC]
  · -- clockwise side
    simp only [belowCount, trueR, trueM, hn, show (1 : ℕ) ≠ 0 by norm_num, ↓reduceIte]
    rw [length_sideA, length_sideC, show 9 - 1 = 8 by norm_num, ← hL, perimeter_conj]
    set pLt' : ℕ → Bool := fun t => decide (θ j + π < θ (j + 9 - t)) with hpLt'
    have hsum : L.countP (fun t => decide (arcLen (e.trans conjL) (-θ j) (2 * π - θ (j + 9 - t)) ≤ bigLambda V)) +
        L.countP (fun t => decide (bigLambda V < arcLen (e.trans conjL) (-θ j) (2 * π - θ (j + 9 - t)) ∧
          (if false = true then arcLen (e.trans conjL) (-θ j) (2 * π - θ (j + 9 - t)) ≤ perimeter e / 2
          else arcLen (e.trans conjL) (-θ j) (2 * π - θ (j + 9 - t)) < perimeter e / 2))) = L.countP pLt' := by
      apply countP_add_of
      intro t ht
      obtain ⟨ht1, ht8⟩ := hmemL t ht
      have h0 : θ (j + 9 - t) ≤ θ j + 2 * π := by
        have := hθ.monotone (show j + 9 - t ≤ j + 9 by omega)
        rwa [hper] at this
      have h0' : θ j ≤ θ (j + 9 - t) := hθ.monotone (by omega)
      rw [arcLen_cw e h0]
      have h1 : θ j + 2 * π < θ (j + 9 - t) + 3 * π := by linarith [pi_pos]
      have hlt := arcLen_lt_half_iff e h0 h1
      have hle := arcLen_le_half_iff e h0 h1
      have hne' : θ (j + 9 - t) ≠ θ j + π := by
        rw [show j + 9 - t = j + (9 - t) by omega]
        exact hne (9 - t) (by omega) (by omega)
      simp only [Bool.false_eq_true, ↓reduceIte, hpLt']
      by_cases hA : arcLen e (θ (j + 9 - t)) (θ j + 2 * π) ≤ bigLambda V
      · have hB : ¬ (bigLambda V < arcLen e (θ (j + 9 - t)) (θ j + 2 * π) ∧
            arcLen e (θ (j + 9 - t)) (θ j + 2 * π) < perimeter e / 2) := fun h => absurd h.1 (not_lt.mpr hA)
        have hC : θ j + π < θ (j + 9 - t) := by
          have := hle.mp (hA.trans hlam0)
          exact lt_of_le_of_ne (by linarith) (Ne.symm hne')
        simp [hA, hB, hC]
      · by_cases hC : θ j + π < θ (j + 9 - t)
        · have hB : bigLambda V < arcLen e (θ (j + 9 - t)) (θ j + 2 * π) ∧
              arcLen e (θ (j + 9 - t)) (θ j + 2 * π) < perimeter e / 2 :=
            ⟨not_le.mp hA, hlt.mpr (by linarith)⟩
          simp [hA, hB, hC]
        · have hB : ¬ (bigLambda V < arcLen e (θ (j + 9 - t)) (θ j + 2 * π) ∧
              arcLen e (θ (j + 9 - t)) (θ j + 2 * π) < perimeter e / 2) :=
            fun h => hC (by linarith [hlt.mp h.2])
          simp [hA, hB, hC]
    rw [hsum]
    set pGt : ℕ → Bool := fun t => decide (θ j + π < θ (j + t)) with hpGt
    have h1 : L.countP pLt' = L.countP pGt := by
      have hperm : (L.map (fun x => 9 - x)).Perm L := perm_rev8
      rw [← hperm.countP_eq pGt, List.countP_map (f := fun x => 9 - x)]
      apply List.countP_congr
      intro t ht
      obtain ⟨ht1, ht8⟩ := hmemL t ht
      simp only [hpLt', hpGt, Function.comp, decide_eq_true_eq]
      rw [show j + 9 - t = j + (9 - t) by omega]
    have h2 : L.countP pGt + cnt = L.countP (fun _ => true) := by
      apply countP_add_of
      intro t ht
      obtain ⟨ht1, ht8⟩ := hmemL t ht
      have := hne t ht1 ht8
      simp only [hpGt]
      rcases lt_or_gt_of_ne this with h | h
      · simp [h, not_lt.mpr h.le]
      · simp [h, not_lt.mpr h.le]
    have hLlen : L.length = 8 := by rw [hL, List.length_map, List.length_range]
    rw [List.countP_true, hLlen] at h2
    rw [h1]
    omega

end L2

end Chord

end FreezeTag
