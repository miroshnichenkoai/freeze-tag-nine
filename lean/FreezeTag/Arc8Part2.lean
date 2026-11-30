import FreezeTag.LinCheckAt
import FreezeTag.Arc8Chunk4
import FreezeTag.Arc8Chunk5
import FreezeTag.Arc8Chunk6

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q2 : List (List Nat × List Tok) := (Arc8E4 ++ Arc8E5 ++ Arc8E6).filter (fun e => e.1.head? == some 2)

theorem Arc8Q2_cover : covers (badSides Arc8P) (Arc8Q2.map Prod.fst) 8 7 [2] = true := by
  decide +kernel

theorem Arc8Q2_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q2 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E4_ok, Arc8E5_ok, Arc8E6_ok, Bool.and_self])

theorem Arc8Part2 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [2]) x)
    (hlev : ∀ l, 1 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q2_ok x hbox 7 [2] Arc8Q2_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
