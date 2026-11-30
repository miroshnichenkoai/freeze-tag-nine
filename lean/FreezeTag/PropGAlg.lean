import Mathlib
import FreezeTag.PropGFinal

/-!
# The finite-dimensional inequality of Proposition G and Lemma B

Parameters `A, B, al, be` (`α, β` of `proofs/disk_strategy.md`) on the set
`Pi = {A ≤ 2, B ≤ 2, A + B ≥ 2.8284271, |al| ≤ 2 - A, |be| ≤ 2 - B}`. With `Λ = A + B`, `su = (Λ + al + be)/2`,
`sv = (Λ - al - be)/2`, `D = AB - al be > 0`, the octagon `R` of Proposition G has half perimeter at most
`(Λ - 2)(γ10 + γ01) + (2 - su) γ1m + (2 - sv) γ11`, where each `γ` is bounded by the smaller of two values
`n / D` coming from two representations `d = λ p + μ q` of the side direction `d` (`|λ| + |μ| = n / D`):

- `d = (1, 0)`:  `2|be| + A|B - be|`,  `2|be| + A|B + be|`;
- `d = (0, 1)`:  `2|al| + B|A - al|`,  `2|al| + B|A + al|`;
- `d = (1, 1)`:  `2(A - be) + A|t|`,  `2(B - al) + B|t|`, `t = be + B - A - al`;
- `d = (1, -1)`: `2(A + be) + A|t'|`, `2(B + al) + B|t'|`, `t' = A - al + be - B`.

`octagonBound` is that upper bound. `propG_alg` (`g1 ≥ margin`, margins 0 and 9/100) and `lemmaB_alg` (the 12
bins of `runs/n9/beta_bins.txt`) state the inequality that Proposition G and Lemma B need.
-/

noncomputable section

namespace FreezeTag.PropG

/-- The upper bound on half the perimeter of the octagon `R`. -/
def octagonBound (A B al be : ℝ) : ℝ :=
  let lam := A + B
  let su := (lam + al + be) / 2
  let sv := (lam - al - be) / 2
  let D := A * B - al * be
  let t := be + B - A - al
  let t' := A - al + be - B
  (lam - 2) * (min (2 * |be| + A * |B - be|) (2 * |be| + A * |B + be|) / D +
      min (2 * |al| + B * |A - al|) (2 * |al| + B * |A + al|) / D) +
    (2 - su) * (min (2 * (A + be) + A * |t'|) (2 * (B + al) + B * |t'|) / D) +
    (2 - sv) * (min (2 * (A - be) + A * |t|) (2 * (B - al) + B * |t|) / D)

/-- The parameter set `Pi`. -/
def InPi (A B al be : ℝ) : Prop :=
  A ≤ 2 ∧ B ≤ 2 ∧ (28284271 : ℝ) / 10000000 ≤ A + B ∧ |al| ≤ 2 - A ∧ |be| ≤ 2 - B

/-- Proposition G, finite-dimensional part: `2Λ - 2 - margin > octagonBound` on `Pi`. -/
theorem propG_alg (margin : ℝ) (hm : margin = 0 ∨ margin = 9 / 100) {A B al be : ℝ} (h : InPi A B al be) :
    octagonBound A B al be < 2 * (A + B) - 2 - margin := by
  have h' : inPi A B al be := h
  have e : octagonBound A B al be = octB A B al be := rfl
  obtain ⟨h1, h2, h3, -, -⟩ := h
  have hlo : ((28284271 : ℤ) : ℝ) / ((10000000 : ℕ) : ℝ) ≤ A + B := by push_cast; linarith
  have hhi : A + B ≤ (((28284271 : ℤ) : ℝ) + ((11715729 : ℤ) : ℝ)) / ((10000000 : ℕ) : ℝ) := by
    push_cast; linarith
  rw [e]
  rcases hm with rfl | rfl
  · have := boundG0 A B al be h' hlo hhi
    push_cast at this; linarith
  · have := boundG9 A B al be h' hlo hhi
    push_cast at this; linarith

/-- The rows `(Λ_lo, Λ_hi, b)` of Lemma B (as in `runs/n9/beta_bins.txt`). -/
def lemmaBRows : List (ℚ × ℚ × ℚ) :=
  [(28284 / 10000, 284 / 100, 747 / 1000), (284 / 100, 286 / 100, 733 / 1000), (286 / 100, 288 / 100, 708 / 1000),
   (288 / 100, 29 / 10, 683 / 1000), (29 / 10, 295 / 100, 658 / 1000), (295 / 100, 3, 601 / 1000),
   (3, 31 / 10, 55 / 100), (31 / 10, 32 / 10, 44 / 100), (32 / 10, 34 / 10, 35 / 100), (34 / 10, 36 / 10, 20 / 100),
   (36 / 10, 38 / 10, 95 / 1000), (38 / 10, 4, 35 / 1000)]

/-- Lemma B, finite-dimensional part: `Λ + b > octagonBound` on `Pi` with `Λ` in the row's bin. -/
theorem lemmaB_alg {lo hi b : ℚ} (hrow : (lo, hi, b) ∈ lemmaBRows) {A B al be : ℝ} (h : InPi A B al be)
    (hlo : (lo : ℝ) ≤ A + B) (hhi : A + B ≤ hi) :
    octagonBound A B al be < (A + B) + b := by
  have h' : inPi A B al be := h
  have e : octagonBound A B al be = octB A B al be := rfl
  rw [e]
  simp only [lemmaBRows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hrow
  rcases hrow with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · obtain ⟨rfl, rfl, rfl⟩ := hr
    have := boundB1 A B al be h' (by push_cast at hlo ⊢; linarith) (by push_cast at hhi ⊢; linarith)
    push_cast at this ⊢; linarith
  · obtain ⟨rfl, rfl, rfl⟩ := hr
    have := boundB2 A B al be h' (by push_cast at hlo ⊢; linarith) (by push_cast at hhi ⊢; linarith)
    push_cast at this ⊢; linarith
  · obtain ⟨rfl, rfl, rfl⟩ := hr
    have := boundB3 A B al be h' (by push_cast at hlo ⊢; linarith) (by push_cast at hhi ⊢; linarith)
    push_cast at this ⊢; linarith
  · obtain ⟨rfl, rfl, rfl⟩ := hr
    have := boundB4 A B al be h' (by push_cast at hlo ⊢; linarith) (by push_cast at hhi ⊢; linarith)
    push_cast at this ⊢; linarith
  · obtain ⟨rfl, rfl, rfl⟩ := hr
    have := boundB5 A B al be h' (by push_cast at hlo ⊢; linarith) (by push_cast at hhi ⊢; linarith)
    push_cast at this ⊢; linarith
  · obtain ⟨rfl, rfl, rfl⟩ := hr
    have := boundB6 A B al be h' (by push_cast at hlo ⊢; linarith) (by push_cast at hhi ⊢; linarith)
    push_cast at this ⊢; linarith
  · obtain ⟨rfl, rfl, rfl⟩ := hr
    have := boundB7 A B al be h' (by push_cast at hlo ⊢; linarith) (by push_cast at hhi ⊢; linarith)
    push_cast at this ⊢; linarith
  · obtain ⟨rfl, rfl, rfl⟩ := hr
    have := boundB8 A B al be h' (by push_cast at hlo ⊢; linarith) (by push_cast at hhi ⊢; linarith)
    push_cast at this ⊢; linarith
  · obtain ⟨rfl, rfl, rfl⟩ := hr
    have := boundB9 A B al be h' (by push_cast at hlo ⊢; linarith) (by push_cast at hhi ⊢; linarith)
    push_cast at this ⊢; linarith
  · obtain ⟨rfl, rfl, rfl⟩ := hr
    have := boundB10 A B al be h' (by push_cast at hlo ⊢; linarith) (by push_cast at hhi ⊢; linarith)
    push_cast at this ⊢; linarith
  · obtain ⟨rfl, rfl, rfl⟩ := hr
    have := boundB11 A B al be h' (by push_cast at hlo ⊢; linarith) (by push_cast at hhi ⊢; linarith)
    push_cast at this ⊢; linarith
  · obtain ⟨rfl, rfl, rfl⟩ := hr
    have := boundB12 A B al be h' (by push_cast at hlo ⊢; linarith) (by push_cast at hhi ⊢; linarith)
    push_cast at this ⊢; linarith

end FreezeTag.PropG
