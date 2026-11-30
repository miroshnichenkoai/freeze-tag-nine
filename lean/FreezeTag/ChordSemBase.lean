import FreezeTag.ChordSem
import FreezeTag.ChordSemBaseAux

open Real Set

noncomputable section

namespace FreezeTag

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

namespace Chord

open FreezeTag.Lin DistEvalAux BaseAux

/-! Meaning of the chord systems: base rows. -/

/-- The base rows hold at a configuration. -/
theorem base_holds (P : Params) (hn : P.n = 9) (e : V ≃ₗ[ℝ] ℂ) (θ : ℕ → ℝ) (hc : Config e P.n θ)
    (hL : 3 ≤ perimeter e / 2 ∧ perimeter e / 2 ≤ 4) (hlam0 : bigLambda V ≤ perimeter e / 2)
    (hbin : (P.lamLo : ℝ) / 10000 ≤ bigLambda V ∧ bigLambda V ≤ (P.lamHi : ℝ) / 10000)
    (hb : perimeter e / 2 - bigLambda V ≤ (P.bHigh : ℝ) / 10000)
    (hg1 : (P.g1Low : ℝ) / 10000 ≤ 2 * bigLambda V - perimeter e / 2 - 2)
    (hrot : ∀ k < P.n, arcLen e (θ k) (θ (k + 1)) ≤ arcLen e (θ 0) (θ 1)) :
    AllHold (base P) (chordX P e θ) ∧ InBox (ub P) (chordX P e θ) := by
  have hn2 : 2 ≤ P.n := by omega
  have hLx : evalF (formL P) (chordX P e θ) = 10000 * (perimeter e / 2) := by
    rw [evalF_formL, sum_chordX P e θ hc (by omega)]
    ring
  have hBx : evalF (formB P) (chordX P e θ) = 10000 * (perimeter e / 2 - bigLambda V) := by
    rw [formB, evalF_var, chordX_beta]
  have hLam : evalF (formLam P) (chordX P e θ) = 10000 * bigLambda V := by
    rw [formLam, evalF_sub, hLx, hBx]
    ring
  have hlam1 : 0 ≤ bigLambda V := by
    have := le_bigLambda (V := V) (u := 0) (v := 0) (by simp) (by simp)
    simpa using this
  refine ⟨?_, inBox P e θ hn2 hc hL.2 hlam0 hlam1⟩
  simp only [base]
  refine allHold_append (allHold_append (allHold_append (allHold_append (allHold_append ?_ ?_) ?_) ?_) ?_) ?_
  · -- gaps are positive
    refine allHold_map (fun k hk => ?_)
    have hk := List.mem_range.mp hk
    rw [holds_ge_true, evalF_var, evalF_zero, chordX_gap P e θ hk]
    have h1 : θ k < θ (k + 1) := hc.mono (by omega)
    have h2 : θ (k + 1) < θ k + 2 * π := by
      rw [← hc.per k]
      exact hc.mono (by omega)
    have := arcLen_pos e h1 h2
    linarith
  · -- bounds on L, β, Λ and g1
    refine allHold_cons ?_ (allHold_cons ?_ (allHold_cons ?_ (allHold_cons ?_ (allHold_cons ?_
      (allHold_cons ?_ (allHold_cons ?_ (allHold_nil _)))))))
    · rw [holds_ge_false, hLx, evalF_cnst]
      simp only [D]
      push_cast
      linarith [hL.1]
    · rw [holds_ge_false, hLx, evalF_cnst]
      simp only [D]
      push_cast
      linarith [hL.2]
    · rw [holds_ge_false, hBx, evalF_zero]
      linarith
    · rw [holds_ge_false, hBx, evalF_cnst]
      linarith
    · rw [holds_ge_false, hLam, evalF_cnst]
      linarith [hbin.1]
    · rw [holds_ge_false, hLam, evalF_cnst]
      linarith [hbin.2]
    · rw [holds_ge_false, evalF_sub, evalF_sub, hLam, hBx, evalF_cnst, evalF_cnst]
      simp only [D]
      push_cast
      linarith
  · -- rotation: gap 0 is a largest gap
    refine allHold_map (fun k hk => ?_)
    have hk := List.mem_range.mp hk
    rw [holds_ge_false, evalF_var, evalF_var, chordX_gap P e θ (by omega : k + 1 < P.n),
      chordX_gap P e θ (by omega : 0 < P.n), zero_add]
    have := hrot (k + 1) (by omega)
    linarith
  · -- Fact M on both arcs and the parallelogram bound for every pair
    refine allHold_flatMap (fun ij hij => ?_)
    obtain ⟨i, j⟩ := ij
    obtain ⟨h1, h2⟩ := mem_pairs.mp hij
    exact pair_holds P e θ hn2 hc h1 h2 hLx hLam
  · -- triangle inequalities among the 2n points
    refine allHold_flatMap (fun t ht => ?_)
    obtain ⟨ha, hb, hc'⟩ := mem_triples ht
    exact allHold_append (allHold_append (triangle_holds P e θ hn2 ha hb hc') (triangle_holds P e θ hn2 ha hc' hb))
      (triangle_holds P e θ hn2 hb hc' ha)
  · -- quadrilateral inequalities for four points in counterclockwise order
    refine allHold_flatMap (fun q hq => ?_)
    obtain ⟨h1, h2, h3, h4⟩ := mem_quads hq
    exact quad_holds P e θ hn2 hc h1 h2 h3 h4

end Chord

end FreezeTag
