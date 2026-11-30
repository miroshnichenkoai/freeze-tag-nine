import FreezeTag.ChordSem
import FreezeTag.ChordSemLevel2AuxComb
import FreezeTag.ChordSemLevel2AuxSide
import FreezeTag.ChordSemLevel2AuxRows

open Real Set

noncomputable section

namespace FreezeTag

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

namespace Chord

open FreezeTag.Lin

/-! Meaning of the chord systems: level 2.

The counts `belowCount` of the chosen sides are the true counts `b_j` (`L2.below_spec`), so `combOrder` lists the
18 points strictly by their angle in `[θ 0, θ 0 + 2π)` (`L2.combOrder_good`), and along such an order all level-2
rows hold (`L2.fullOrderRows_hold`). -/

/-- Level 2: for the true sides of all points (each with at least two window points), the combinatorial order is
the true cyclic order of the 2n points and the level-2 rows hold. -/
theorem level2_holds (P : Params) (hn : P.n = 9) (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) (hc : Config e P.n θ)
    (hnd : Nondegenerate e P.n θ) (hlam0 : bigLambda V ≤ perimeter e / 2) (side : ℕ → ℕ)
    (hside : ∀ i < P.n, side i < 2) :
    AllHold (((combOrder P ((List.range P.n).map (fun i =>
        (side i, trueR e θ P.n i (side i), trueM e θ P.n i (side i))))).bind (fullOrderRows P)).getD [])
      (chordX P e θ) := by
  have hper : ∀ k, θ (k + 9) = θ k + 2 * π := hn ▸ hc.per
  have hθ := hc.mono
  cases hco : combOrder P ((List.range P.n).map (fun i =>
      (side i, trueR e θ P.n i (side i), trueM e θ P.n i (side i)))) with
  | none => simp [AllHold]
  | some ord =>
    cases hfo : fullOrderRows P ord with
    | none => simp [hfo, AllHold]
    | some rows =>
      simp only [Option.bind_some, hfo, Option.getD_some]
      set bl := ((List.range P.n).map (fun i =>
        (side i, trueR e θ P.n i (side i), trueM e θ P.n i (side i)))).map (belowCount P) with hbl
      have hB : ∀ j < 9, bl.getD j 0 ≤ 8 ∧ θ (j + bl.getD j 0) < θ j + π ∧
          θ j + π < θ (j + bl.getD j 0 + 1) := by
        intro j hj
        have hj' : j < P.n := by omega
        have e1 : bl.getD j 0 = belowCount P (side j, trueR e θ P.n j (side j), trueM e θ P.n j (side j)) := by
          rw [hbl, List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact hj')]
          simp
        rw [e1]
        exact L2.below_spec P hn e θ hc hnd hlam0 (hside j hj') hj
      obtain ⟨hlen, hlt, hsort⟩ := L2.combOrder_good P hn _ hθ hper hbl.symm hB hco
      refine L2.fullOrderRows_hold P hn e θ ord hlen hlt _ (θ 0) hsort ?_ hfo
      intro u hu
      have hr := L2.psi_range (B := fun j => bl.getD j 0) hθ hper hB u hu
      refine ⟨hr.1, hr.2, ?_⟩
      unfold pt L2.psi
      by_cases h : u < 9
      · simp [h]
      · simp only [h, ↓reduceIte]
        rw [Function.Periodic.sub_eq (Function.Periodic.nat_mul (circlePt_add_two_pi e) _), circlePt_add_pi]

end Chord

end FreezeTag
