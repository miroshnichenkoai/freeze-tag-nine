import FreezeTag.LinCheckAt
import FreezeTag.Arc8Chunk10
import FreezeTag.Arc8Chunk11
import FreezeTag.Arc8Chunk12
import FreezeTag.Arc8Chunk13

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q18 : List (List Nat × List Tok) := (Arc8E10 ++ Arc8E11 ++ Arc8E12 ++ Arc8E13).filter (fun e => e.1.head? == some 18)

theorem Arc8Q18_cover : covers (badSides Arc8P) (Arc8Q18.map Prod.fst) 8 7 [18] = true := by
  decide +kernel

theorem Arc8Q18_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q18 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E10_ok, Arc8E11_ok, Arc8E12_ok, Arc8E13_ok, Bool.and_self])

theorem Arc8Part18 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [18]) x)
    (hlev : ∀ l, 1 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q18_ok x hbox 7 [18] Arc8Q18_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
