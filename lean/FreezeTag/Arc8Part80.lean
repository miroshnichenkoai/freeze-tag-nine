import FreezeTag.LinCheckAt
import FreezeTag.Arc8Chunk77
import FreezeTag.Arc8Chunk78
import FreezeTag.Arc8Chunk79
import FreezeTag.Arc8Chunk80
import FreezeTag.Arc8Chunk81
import FreezeTag.Arc8Chunk82
import FreezeTag.Arc8Chunk83
import FreezeTag.Arc8Chunk84
import FreezeTag.Arc8Chunk85
import FreezeTag.Arc8Chunk86
import FreezeTag.Arc8Chunk87

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q80 : List (List Nat × List Tok) := (Arc8E77 ++ Arc8E78 ++ Arc8E79 ++ Arc8E80 ++ Arc8E81 ++ Arc8E82 ++ Arc8E83 ++ Arc8E84 ++ Arc8E85 ++ Arc8E86 ++ Arc8E87).filter (fun e => e.1.head? == some 80)

theorem Arc8Q80_cover : covers (badSides Arc8P) (Arc8Q80.map Prod.fst) 8 7 [80] = true := by
  decide +kernel

theorem Arc8Q80_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q80 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E77_ok, Arc8E78_ok, Arc8E79_ok, Arc8E80_ok, Arc8E81_ok, Arc8E82_ok, Arc8E83_ok, Arc8E84_ok, Arc8E85_ok, Arc8E86_ok, Arc8E87_ok, Bool.and_self])

theorem Arc8Part80 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [80]) x)
    (hlev : ∀ l, 1 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q80_ok x hbox 7 [80] Arc8Q80_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
