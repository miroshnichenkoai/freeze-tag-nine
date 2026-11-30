import FreezeTag.LinCheckAt
import FreezeTag.Arc8Chunk99
import FreezeTag.Arc8Chunk100
import FreezeTag.Arc8Chunk101
import FreezeTag.Arc8Chunk102
import FreezeTag.Arc8Chunk103
import FreezeTag.Arc8Chunk104
import FreezeTag.Arc8Chunk105
import FreezeTag.Arc8Chunk106
import FreezeTag.Arc8Chunk107
import FreezeTag.Arc8Chunk108

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q82 : List (List Nat × List Tok) := (Arc8E99 ++ Arc8E100 ++ Arc8E101 ++ Arc8E102 ++ Arc8E103 ++ Arc8E104 ++ Arc8E105 ++ Arc8E106 ++ Arc8E107 ++ Arc8E108).filter (fun e => e.1.head? == some 82)

theorem Arc8Q82_cover : covers (badSides Arc8P) (Arc8Q82.map Prod.fst) 8 7 [82] = true := by
  decide +kernel

theorem Arc8Q82_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q82 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E99_ok, Arc8E100_ok, Arc8E101_ok, Arc8E102_ok, Arc8E103_ok, Arc8E104_ok, Arc8E105_ok, Arc8E106_ok, Arc8E107_ok, Arc8E108_ok, Bool.and_self])

theorem Arc8Part82 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [82]) x)
    (hlev : ∀ l, 1 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q82_ok x hbox 7 [82] Arc8Q82_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
