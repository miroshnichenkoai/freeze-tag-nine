import FreezeTag.LinCheckAt
import FreezeTag.Arc8Chunk68
import FreezeTag.Arc8Chunk69
import FreezeTag.Arc8Chunk70
import FreezeTag.Arc8Chunk71
import FreezeTag.Arc8Chunk72
import FreezeTag.Arc8Chunk73
import FreezeTag.Arc8Chunk74
import FreezeTag.Arc8Chunk75
import FreezeTag.Arc8Chunk76
import FreezeTag.Arc8Chunk77

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q79 : List (List Nat × List Tok) := (Arc8E68 ++ Arc8E69 ++ Arc8E70 ++ Arc8E71 ++ Arc8E72 ++ Arc8E73 ++ Arc8E74 ++ Arc8E75 ++ Arc8E76 ++ Arc8E77).filter (fun e => e.1.head? == some 79)

theorem Arc8Q79_cover : covers (badSides Arc8P) (Arc8Q79.map Prod.fst) 8 7 [79] = true := by
  decide +kernel

theorem Arc8Q79_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q79 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E68_ok, Arc8E69_ok, Arc8E70_ok, Arc8E71_ok, Arc8E72_ok, Arc8E73_ok, Arc8E74_ok, Arc8E75_ok, Arc8E76_ok, Arc8E77_ok, Bool.and_self])

theorem Arc8Part79 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [79]) x)
    (hlev : ∀ l, 1 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q79_ok x hbox 7 [79] Arc8Q79_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
