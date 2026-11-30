import FreezeTag.LinCheckAt

/-! One step down the tree: the constraints of a child node. -/

namespace FreezeTag.Lin

theorem nodeCons_snoc (opts : ℕ → List (List Row)) (base : List Row) (path : List ℕ) {k : ℕ}
    (hk : k < (opts path.length).length) :
    nodeCons opts base (path ++ [k]) = nodeCons opts base path ++ (opts path.length)[k] := by
  simp [nodeCons, List.zipIdx_append, List.getElem?_eq_getElem hk]

theorem allHold_child (opts : ℕ → List (List Row)) (base : List Row) (path : List ℕ) {k : ℕ}
    (hk : k < (opts path.length).length) {x : ℕ → ℝ} (hx : AllHold (nodeCons opts base path) x)
    (hox : AllHold (opts path.length)[k] x) : AllHold (nodeCons opts base (path ++ [k])) x := by
  rw [nodeCons_snoc opts base path hk]
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact hx r h
  · exact hox r h

end FreezeTag.Lin
