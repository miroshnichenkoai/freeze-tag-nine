import FreezeTag.LinCheckAt
import FreezeTag.Arc8Chunk34
import FreezeTag.Arc8Chunk35
import FreezeTag.Arc8Chunk36

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q62 : List (List Nat × List Tok) := (Arc8E34 ++ Arc8E35 ++ Arc8E36).filter (fun e => e.1.head? == some 62)

theorem Arc8Q62_cover : covers (badSides Arc8P) (Arc8Q62.map Prod.fst) 8 7 [62] = true := by
  decide +kernel

theorem Arc8Q62_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q62 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E34_ok, Arc8E35_ok, Arc8E36_ok, Bool.and_self])

theorem Arc8Part62 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [62]) x)
    (hlev : ∀ l, 1 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q62_ok x hbox 7 [62] Arc8Q62_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
