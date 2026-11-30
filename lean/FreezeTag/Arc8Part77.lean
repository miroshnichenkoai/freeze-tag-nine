import FreezeTag.LinCheckAt
import FreezeTag.Arc8Chunk50
import FreezeTag.Arc8Chunk51
import FreezeTag.Arc8Chunk52
import FreezeTag.Arc8Chunk53
import FreezeTag.Arc8Chunk54
import FreezeTag.Arc8Chunk55
import FreezeTag.Arc8Chunk56
import FreezeTag.Arc8Chunk57
import FreezeTag.Arc8Chunk58
import FreezeTag.Arc8Chunk59
import FreezeTag.Arc8Chunk60
import FreezeTag.Arc8Chunk61

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q77 : List (List Nat × List Tok) := (Arc8E50 ++ Arc8E51 ++ Arc8E52 ++ Arc8E53 ++ Arc8E54 ++ Arc8E55 ++ Arc8E56 ++ Arc8E57 ++ Arc8E58 ++ Arc8E59 ++ Arc8E60 ++ Arc8E61).filter (fun e => e.1.head? == some 77)

theorem Arc8Q77_cover : covers (badSides Arc8P) (Arc8Q77.map Prod.fst) 8 7 [77] = true := by
  decide +kernel

theorem Arc8Q77_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q77 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E50_ok, Arc8E51_ok, Arc8E52_ok, Arc8E53_ok, Arc8E54_ok, Arc8E55_ok, Arc8E56_ok, Arc8E57_ok, Arc8E58_ok, Arc8E59_ok, Arc8E60_ok, Arc8E61_ok, Bool.and_self])

theorem Arc8Part77 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [77]) x)
    (hlev : ∀ l, 1 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q77_ok x hbox 7 [77] Arc8Q77_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
