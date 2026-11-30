import FreezeTag.LinCheckAt
import FreezeTag.Arc8Chunk113

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q89 : List (List Nat × List Tok) := (Arc8E113).filter (fun e => e.1.head? == some 89)

theorem Arc8Q89_cover : covers (badSides Arc8P) (Arc8Q89.map Prod.fst) 8 7 [89] = true := by
  decide +kernel

theorem Arc8Q89_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q89 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E113_ok, Bool.and_self])

theorem Arc8Part89 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [89]) x)
    (hlev : ∀ l, 1 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q89_ok x hbox 7 [89] Arc8Q89_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
