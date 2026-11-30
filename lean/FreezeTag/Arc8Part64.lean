import FreezeTag.LinCheckAt
import FreezeTag.Arc8Chunk37
import FreezeTag.Arc8Chunk38
import FreezeTag.Arc8Chunk39

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q64 : List (List Nat × List Tok) := (Arc8E37 ++ Arc8E38 ++ Arc8E39).filter (fun e => e.1.head? == some 64)

theorem Arc8Q64_cover : covers (badSides Arc8P) (Arc8Q64.map Prod.fst) 8 7 [64] = true := by
  decide +kernel

theorem Arc8Q64_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q64 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E37_ok, Arc8E38_ok, Arc8E39_ok, Bool.and_self])

theorem Arc8Part64 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [64]) x)
    (hlev : ∀ l, 1 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q64_ok x hbox 7 [64] Arc8Q64_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
