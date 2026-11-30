import Mathlib

/-!
# Challenge: the boundary form of BCGH Conjecture 6 for at most nine points

The statement of `FreezeTag.boundary_form_le_nine` and every definition it uses, with Mathlib as the
only import. The definitions are copied from `FreezeTag/Defs.lean` (code verbatim). `lake comparator`
(configured by `comparator.json`) checks that `Solution.lean` proves exactly this statement, with no
axioms beyond `propext`, `Classical.choice` and `Quot.sound`, and that Lean's kernel and the
external kernel `nanoda` accept the proof.

`V` is a real normed space of dimension 2, `WTree` a wake-up schedule (`node p l r` wakes `p`; the
two robots then at `p` carry out `l` and `r`), `WTree.span x T` the time at which the last robot of
`T` is woken when one robot leaves `x` at time 0, and `bigLambda V` the constant Λ of Bonichon,
Casteigts, Gavoille and Hanusse.
-/

open Real Set Metric

noncomputable section

namespace FreezeTag

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Λ: the supremum of `‖u + v‖ + ‖u - v‖` over the unit ball. -/
def bigLambda (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : ℝ :=
  sSup {r : ℝ | ∃ u v : V, ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ r = ‖u + v‖ + ‖u - v‖}

/-- The James constant: the supremum of `min ‖x + y‖ ‖x - y‖` over unit vectors. -/
def jamesConst (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : ℝ :=
  sSup {r : ℝ | ∃ x y : V, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ r = min ‖x + y‖ ‖x - y‖}

/-- A wake-up schedule: `node p l r` wakes `p`; the two robots then at `p` carry out `l` and `r`. -/
inductive WTree (V : Type*) where
  | nil : WTree V
  | node : V → WTree V → WTree V → WTree V

/-- The points woken by a schedule. -/
def WTree.points : WTree V → List V
  | .nil => []
  | .node p l r => p :: (l.points ++ r.points)

/-- The time at which the last robot of `T` is woken when one robot leaves `x` at time 0 for the
root of `T`. -/
def WTree.span : V → WTree V → ℝ
  | _, .nil => 0
  | x, .node p l r => ‖p - x‖ + max (WTree.span p l) (WTree.span p r)

/-- The unit circle, parametrized by the angle of a linear equivalence with `ℂ`. -/
def circlePt (e : V ≃ₗ[ℝ] ℂ) (θ : ℝ) : V :=
  ‖e.symm (Complex.exp (θ * Complex.I))‖⁻¹ • e.symm (Complex.exp (θ * Complex.I))

/-- The length of the unit circle in its own norm, through the parametrization `circlePt e`. -/
def perimeter (e : V ≃ₗ[ℝ] ℂ) : ℝ :=
  (eVariationOn (circlePt e) (Icc 0 (2 * π))).toReal

section

variable [FiniteDimensional ℝ V]

/-- The boundary form of BCGH Conjecture 6 for at most nine points. -/
theorem boundary_form_le_nine (hdim : Module.finrank ℝ V = 2) (P : Finset V) (hP : ∀ p ∈ P, ‖p‖ = 1)
    (hcard : P.card ≤ 9) :
    ∃ T : WTree V, (∀ p, p ∈ T.points ↔ p ∈ P) ∧ T.points.Nodup ∧ T.span 0 ≤ 1 + bigLambda V := by
  sorry

end

end FreezeTag
