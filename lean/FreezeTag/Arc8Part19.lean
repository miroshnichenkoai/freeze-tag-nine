import FreezeTag.LinCheckAt
import FreezeTag.Arc8Chunk13
import FreezeTag.Arc8Chunk14
import FreezeTag.Arc8Chunk15
import FreezeTag.Arc8Chunk16

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q19 : List (List Nat × List Tok) := (Arc8E13 ++ Arc8E14 ++ Arc8E15 ++ Arc8E16).filter (fun e => e.1.head? == some 19)

theorem Arc8Q19_cover : covers (badSides Arc8P) (Arc8Q19.map Prod.fst) 8 7 [19] = true := by
  decide +kernel

theorem Arc8Q19_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q19 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E13_ok, Arc8E14_ok, Arc8E15_ok, Arc8E16_ok, Bool.and_self])

theorem Arc8Part19 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [19]) x)
    (hlev : ∀ l, 1 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q19_ok x hbox 7 [19] Arc8Q19_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
