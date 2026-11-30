import FreezeTag.LinCheckAt
import FreezeTag.Arc8Chunk260
import FreezeTag.Arc8Chunk261
import FreezeTag.Arc8Chunk262

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q100 : List (List Nat × List Tok) := (Arc8E260 ++ Arc8E261 ++ Arc8E262).filter (fun e => e.1.head? == some 100)

theorem Arc8Q100_cover : covers (badSides Arc8P) (Arc8Q100.map Prod.fst) 8 7 [100] = true := by
  decide +kernel

theorem Arc8Q100_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q100 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E260_ok, Arc8E261_ok, Arc8E262_ok, Bool.and_self])

theorem Arc8Part100 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [100]) x)
    (hlev : ∀ l, 1 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q100_ok x hbox 7 [100] Arc8Q100_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
