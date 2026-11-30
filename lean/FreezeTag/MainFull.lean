import FreezeTag.MainFact1
import FreezeTag.Fact1Proof

/-!
# The boundary form for at most nine points, without hypotheses

`boundary_form_le_nine`: in every 2-dimensional real normed space, every set of at most nine points
of the unit sphere can be woken from the origin by a wake-up tree that visits each point once, by
time `1 + Λ`. The three facts of Minkowski geometry that `boundary_form_le_nine_formal` takes as
hypotheses are proved in `GaoLau.lean` (the James constant), `Golab.lean` (the perimeter lies in
`[6, 8]`) and `Fact1Proof.lean` (BCGH Fact 1 in polygon form).
-/

namespace FreezeTag

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The boundary form of BCGH Conjecture 6 for at most nine points, without hypotheses. -/
theorem boundary_form_le_nine (hdim : Module.finrank ℝ V = 2) (P : Finset V) (hP : ∀ p ∈ P, ‖p‖ = 1)
    (hcard : P.card ≤ 9) :
    ∃ T : WTree V, (∀ p, p ∈ T.points ↔ p ∈ P) ∧ T.points.Nodup ∧ T.span 0 ≤ 1 + bigLambda V :=
  boundary_form_le_nine_of_fact1 hdim (fact1_of_finrank hdim) P hP hcard

end FreezeTag
