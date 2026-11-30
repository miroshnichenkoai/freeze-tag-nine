import Mathlib

/-!
# Freeze-tag in a normed plane: definitions and the main statement

`V` is a real normed space of dimension 2, `K` its closed unit ball and `∂K` the unit sphere. One robot is awake at
the origin; sleeping robots sit at the points of a finite set `P`. A robot wakes a sleeping one by moving to it;
both can then move on. `WTree` encodes a wake-up schedule: the root is the first point woken, and at every woken
point the two robots there continue with the two subtrees. `WTree.span x T` is the time at which the last robot of
`T` is woken when one robot leaves `x` at time 0 for the root of `T`.

`bigLambda V` is the constant Λ of Bonichon, Casteigts, Gavoille and Hanusse: the supremum of `‖u + v‖ + ‖u - v‖`
over `u, v` in the unit ball (half the perimeter of the largest inscribed parallelogram). The boundary form of
their Conjecture 6 says that every finite `P ⊆ ∂K` can be woken by time `1 + Λ`; `FreezeTag/Main.lean` proves it
for `|P| ≤ 9` (`boundary_form_le_nine_formal`), given published theorems as hypotheses.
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

/-- The time at which the last robot of `T` is woken when one robot leaves `x` at time 0 for the root of `T`. -/
def WTree.span : V → WTree V → ℝ
  | _, .nil => 0
  | x, .node p l r => ‖p - x‖ + max (WTree.span p l) (WTree.span p r)

/-- The unit circle, parametrized by the angle of a linear equivalence with `ℂ`. -/
def circlePt (e : V ≃ₗ[ℝ] ℂ) (θ : ℝ) : V :=
  ‖e.symm (Complex.exp (θ * Complex.I))‖⁻¹ • e.symm (Complex.exp (θ * Complex.I))

/-- The length of the unit circle in its own norm, through the parametrization `circlePt e`. -/
def perimeter (e : V ≃ₗ[ℝ] ℂ) : ℝ :=
  (eVariationOn (circlePt e) (Icc 0 (2 * π))).toReal

end FreezeTag
