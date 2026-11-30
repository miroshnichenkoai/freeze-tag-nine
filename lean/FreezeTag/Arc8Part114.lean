import FreezeTag.LinCheckAt
import FreezeTag.Arc8Chunk316
import FreezeTag.Arc8Chunk317
import FreezeTag.Arc8Chunk318
import FreezeTag.Arc8Chunk319

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q114 : List (List Nat × List Tok) := (Arc8E316 ++ Arc8E317 ++ Arc8E318 ++ Arc8E319).filter (fun e => e.1.head? == some 114)

theorem Arc8Q114_cover : covers (badSides Arc8P) (Arc8Q114.map Prod.fst) 8 7 [114] = true := by
  decide +kernel

theorem Arc8Q114_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q114 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E316_ok, Arc8E317_ok, Arc8E318_ok, Arc8E319_ok, Bool.and_self])

theorem Arc8Part114 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [114]) x)
    (hlev : ∀ l, 1 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q114_ok x hbox 7 [114] Arc8Q114_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
