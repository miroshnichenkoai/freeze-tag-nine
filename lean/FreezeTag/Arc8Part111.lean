import FreezeTag.LinCheckAt
import FreezeTag.Arc8Chunk314
import FreezeTag.Arc8Chunk315
import FreezeTag.Arc8Chunk316

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q111 : List (List Nat × List Tok) := (Arc8E314 ++ Arc8E315 ++ Arc8E316).filter (fun e => e.1.head? == some 111)

theorem Arc8Q111_cover : covers (badSides Arc8P) (Arc8Q111.map Prod.fst) 8 7 [111] = true := by
  decide +kernel

theorem Arc8Q111_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q111 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E314_ok, Arc8E315_ok, Arc8E316_ok, Bool.and_self])

theorem Arc8Part111 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [111]) x)
    (hlev : ∀ l, 1 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q111_ok x hbox 7 [111] Arc8Q111_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
