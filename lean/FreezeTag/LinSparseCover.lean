import FreezeTag.LinSparse

/-! Splitting a cover check: monotonicity in the set of entry paths, and the step from the children to a node. -/

namespace FreezeTag.Lin

theorem coversHS_mono (opts : List (Nat × Nat) → Nat → Option (List (List SRow))) (hint : List (Nat × Nat) → Nat)
    {ps ps' : List (List (Nat × Nat))} (hsub : ∀ q, ps.contains q = true → ps'.contains q = true) :
    ∀ (f : Nat) (p : List (Nat × Nat)), coversHS opts ps hint f p = true → coversHS opts ps' hint f p = true := by
  intro f
  induction f with
  | zero =>
    intro p h
    simp only [coversHS, Bool.or_false] at h ⊢
    exact hsub p h
  | succ f ih =>
    intro p h
    simp only [coversHS, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact Or.inl (hsub p h)
    · right
      cases hos : opts p (hint p) with
      | none => simp [hos] at h
      | some os =>
        simp only [hos, List.all_eq_true, List.mem_range] at h ⊢
        exact fun j hj => ih _ (h j hj)

theorem coversHS_of_children (opts : List (Nat × Nat) → Nat → Option (List (List SRow)))
    (hint : List (Nat × Nat) → Nat) (ps : List (List (Nat × Nat))) (f : Nat) (p : List (Nat × Nat))
    (os : List (List SRow)) (hos : opts p (hint p) = some os)
    (h : ∀ j, j < os.length → coversHS opts ps hint f (p ++ [(hint p, j)]) = true) :
    coversHS opts ps hint (f + 1) p = true := by
  simp only [coversHS, Bool.or_eq_true, hos, List.all_eq_true, List.mem_range]
  exact Or.inr h

end FreezeTag.Lin
