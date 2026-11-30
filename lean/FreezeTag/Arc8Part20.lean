import FreezeTag.LinCheckAt
import FreezeTag.Arc8Chunk16
import FreezeTag.Arc8Chunk17
import FreezeTag.Arc8Chunk18
import FreezeTag.Arc8Chunk19

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q20 : List (List Nat × List Tok) := (Arc8E16 ++ Arc8E17 ++ Arc8E18 ++ Arc8E19).filter (fun e => e.1.head? == some 20)

theorem Arc8Q20_cover : covers (badSides Arc8P) (Arc8Q20.map Prod.fst) 8 7 [20] = true := by
  decide +kernel

theorem Arc8Q20_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q20 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E16_ok, Arc8E17_ok, Arc8E18_ok, Arc8E19_ok, Bool.and_self])

theorem Arc8Part20 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [20]) x)
    (hlev : ∀ l, 1 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q20_ok x hbox 7 [20] Arc8Q20_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
