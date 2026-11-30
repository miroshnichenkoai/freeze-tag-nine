import FreezeTag.Main
import FreezeTag.GaoLau
import FreezeTag.Golab

/-!
# The boundary form for at most nine points, assuming only Fact 1

`boundary_form_le_nine_of_fact1`: `boundary_form_le_nine_formal` with Gołąb's theorem
(`perimeter_ge_six`, `perimeter_le_eight`) and the theorem of Gao and Lau (`jamesConst_ge_sqrt_two`)
proved, so that BCGH Fact 1 in the polygon form `Fact1` is the only remaining hypothesis.
-/

open Real

noncomputable section

namespace FreezeTag

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The boundary form for at most nine points, given only `Fact1`: a schedule within `1 + Λ` that
wakes each point of `P` exactly once. -/
theorem boundary_form_le_nine_of_fact1 (hdim : Module.finrank ℝ V = 2) (hF : Fact1 V)
    (P : Finset V) (hP : ∀ p ∈ P, ‖p‖ = 1) (hcard : P.card ≤ 9) :
    ∃ T : WTree V, (∀ p, p ∈ T.points ↔ p ∈ P) ∧ T.points.Nodup ∧ T.span 0 ≤ 1 + bigLambda V :=
  boundary_form_le_nine_formal hdim
    (fun e => ⟨perimeter_ge_six hdim e, perimeter_le_eight hdim hF e⟩)
    (jamesConst_ge_sqrt_two hdim) hF P hP hcard

end FreezeTag
