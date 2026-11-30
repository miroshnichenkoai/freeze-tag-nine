import FreezeTag.LinCheckAt
import FreezeTag.Arc8Chunk2
import FreezeTag.Arc8Chunk3
import FreezeTag.Arc8Chunk4

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q1 : List (List Nat × List Tok) := (Arc8E2 ++ Arc8E3 ++ Arc8E4).filter (fun e => e.1.head? == some 1)

theorem Arc8Q1_cover : covers (badSides Arc8P) (Arc8Q1.map Prod.fst) 8 7 [1] = true := by
  decide +kernel

theorem Arc8Q1_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q1 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E2_ok, Arc8E3_ok, Arc8E4_ok, Bool.and_self])

theorem Arc8Part1 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [1]) x)
    (hlev : ∀ l, 1 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q1_ok x hbox 7 [1] Arc8Q1_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
