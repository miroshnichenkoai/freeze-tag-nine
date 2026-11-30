import FreezeTag.Circle
import FreezeTag.PropGAlg
import FreezeTag.PropGGeomAuxCore

/-!
# Proposition G and Lemma B: the geometric part

`Fact1 V` is BCGH Fact 1 (the perimeter in a norm is monotone under inclusion of convex sets) in the form used:
if the unit ball lies in the convex hull of points `q_0, ..., q_m`, listed cyclically so that every edge
`q_i q_{i+1}` lies on a supporting line of all the points, then the unit circle is not longer than the closed
polygonal line through them.

`exists_octagon`: with the extremal pair `u, v` (`‖u + v‖ + ‖u - v‖ = Λ`), `A = ‖u + v‖`, `B = ‖u - v‖` and
`al = f₊(u - v)`, `be = f₋(u + v)` for norming functionals `f₊, f₋`, the parameters lie in `Pi` and half the
perimeter is at most `octagonBound`: the unit ball lies in the octagon `R` cut out by `|f₊| ≤ 1`, `|f₋| ≤ 1`,
`|f₊ + f₋| ≤ su`, `|f₊ - f₋| ≤ sv`, Fact 1 bounds the perimeter by that of `R`, and each side of `R` is a
multiple of a direction `d = λ p + μ q` with `p, q` in the unit ball, so `‖d‖ ≤ |λ| + |μ|`.
-/

open Real Set

noncomputable section

namespace FreezeTag

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- BCGH Fact 1, for polygons with supporting edges. -/
def Fact1 (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] : Prop :=
  ∀ (e : V ≃ₗ[ℝ] ℂ) (m : ℕ) (q : Fin (m + 1) → V),
    Metric.closedBall (0 : V) 1 ⊆ convexHull ℝ (Set.range q) →
    (∀ i : Fin (m + 1), ∃ f : V →L[ℝ] ℝ, f ≠ 0 ∧ f (q (i + 1)) = f (q i) ∧ ∀ j, f (q j) ≤ f (q i)) →
    perimeter e ≤ ∑ i, ‖q (i + 1) - q i‖

/-- The octagon parameters of Proposition G. -/
theorem exists_octagon (hdim : Module.finrank ℝ V = 2) (hF : Fact1 V) (hJames : √2 ≤ jamesConst V)
    (e : V ≃ₗ[ℝ] ℂ) :
    ∃ A B al be : ℝ, PropG.InPi A B al be ∧ A + B = bigLambda V ∧ perimeter e / 2 ≤ PropG.octagonBound A B al be := by
  -- `octagon_core`: this statement with `Fact1` (for `e`, `m = 7`) and `octagonBound` unfolded.
  obtain ⟨A, B, al, be, hPi, hlam, hper⟩ := Octagon.octagon_core hdim e (hF e 7) hJames
  exact ⟨A, B, al, be, hPi, hlam, hper⟩

/-- Proposition G: `g1 = 2Λ - L - 2 > margin` for the margins 0 and 9/100. -/
theorem propG (hdim : Module.finrank ℝ V = 2) (hF : Fact1 V) (hJames : √2 ≤ jamesConst V) (e : V ≃ₗ[ℝ] ℂ)
    (margin : ℝ) (hm : margin = 0 ∨ margin = 9 / 100) :
    margin < 2 * bigLambda V - perimeter e / 2 - 2 := by
  obtain ⟨A, B, al, be, hPi, hlam, hper⟩ := exists_octagon hdim hF hJames e
  have := PropG.propG_alg margin hm hPi
  rw [← hlam]
  linarith

/-- Lemma B: `β = L - Λ < b` for `Λ` in a bin of the table. -/
theorem lemmaB (hdim : Module.finrank ℝ V = 2) (hF : Fact1 V) (hJames : √2 ≤ jamesConst V) (e : V ≃ₗ[ℝ] ℂ)
    {lo hi b : ℚ} (hrow : (lo, hi, b) ∈ PropG.lemmaBRows) (hlo : (lo : ℝ) ≤ bigLambda V)
    (hhi : bigLambda V ≤ hi) :
    perimeter e / 2 - bigLambda V < b := by
  obtain ⟨A, B, al, be, hPi, hlam, hper⟩ := exists_octagon hdim hF hJames e
  rw [← hlam] at hlo hhi ⊢
  have := PropG.lemmaB_alg hrow hPi hlo hhi
  linarith

end FreezeTag
