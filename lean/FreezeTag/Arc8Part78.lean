import FreezeTag.LinCheckAt
import FreezeTag.Arc8Chunk61
import FreezeTag.Arc8Chunk62
import FreezeTag.Arc8Chunk63
import FreezeTag.Arc8Chunk64
import FreezeTag.Arc8Chunk65
import FreezeTag.Arc8Chunk66
import FreezeTag.Arc8Chunk67
import FreezeTag.Arc8Chunk68

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q78 : List (List Nat × List Tok) := (Arc8E61 ++ Arc8E62 ++ Arc8E63 ++ Arc8E64 ++ Arc8E65 ++ Arc8E66 ++ Arc8E67 ++ Arc8E68).filter (fun e => e.1.head? == some 78)

theorem Arc8Q78_cover : covers (badSides Arc8P) (Arc8Q78.map Prod.fst) 8 7 [78] = true := by
  decide +kernel

theorem Arc8Q78_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q78 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E61_ok, Arc8E62_ok, Arc8E63_ok, Arc8E64_ok, Arc8E65_ok, Arc8E66_ok, Arc8E67_ok, Arc8E68_ok, Bool.and_self])

theorem Arc8Part78 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [78]) x)
    (hlev : ∀ l, 1 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q78_ok x hbox 7 [78] Arc8Q78_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
