import FreezeTag.LinCheckAt
import FreezeTag.Arc8Chunk29
import FreezeTag.Arc8Chunk30
import FreezeTag.Arc8Chunk31

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q59 : List (List Nat × List Tok) := (Arc8E29 ++ Arc8E30 ++ Arc8E31).filter (fun e => e.1.head? == some 59)

theorem Arc8Q59_cover : covers (badSides Arc8P) (Arc8Q59.map Prod.fst) 8 7 [59] = true := by
  decide +kernel

theorem Arc8Q59_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q59 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E29_ok, Arc8E30_ok, Arc8E31_ok, Bool.and_self])

theorem Arc8Part59 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [59]) x)
    (hlev : ∀ l, 1 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q59_ok x hbox 7 [59] Arc8Q59_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
