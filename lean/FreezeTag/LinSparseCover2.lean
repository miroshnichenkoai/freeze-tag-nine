import FreezeTag.LinSparseCover

/-! The step from the children to a node, given only the number of options. -/

namespace FreezeTag.Lin

theorem coversHS_of_len (opts : List (Nat × Nat) → Nat → Option (List (List SRow)))
    (hint : List (Nat × Nat) → Nat) (ps : List (List (Nat × Nat))) (f : Nat) (p : List (Nat × Nat)) (n : Nat)
    (hlen : (opts p (hint p)).map List.length = some n)
    (h : ∀ j, j < n → coversHS opts ps hint f (p ++ [(hint p, j)]) = true) :
    coversHS opts ps hint (f + 1) p = true := by
  cases hos : opts p (hint p) with
  | none => simp [hos] at hlen
  | some os =>
    simp only [hos, Option.map_some, Option.some.injEq] at hlen
    exact coversHS_of_children opts hint ps f p os hos (fun j hj => h j (hlen ▸ hj))

end FreezeTag.Lin
