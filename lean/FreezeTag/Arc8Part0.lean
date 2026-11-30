import FreezeTag.LinCheckAt
import FreezeTag.Arc8Chunk0
import FreezeTag.Arc8Chunk1
import FreezeTag.Arc8Chunk2

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q0 : List (List Nat × List Tok) := (Arc8E0 ++ Arc8E1 ++ Arc8E2).filter (fun e => e.1.head? == some 0)

theorem Arc8Q0_cover : covers (badSides Arc8P) (Arc8Q0.map Prod.fst) 8 7 [0] = true := by
  decide +kernel

theorem Arc8Q0_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q0 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E0_ok, Arc8E1_ok, Arc8E2_ok, Bool.and_self])

theorem Arc8Part0 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [0]) x)
    (hlev : ∀ l, 1 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q0_ok x hbox 7 [0] Arc8Q0_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
