import FreezeTag.LinCheckAt
import FreezeTag.Arc8Chunk42
import FreezeTag.Arc8Chunk43
import FreezeTag.Arc8Chunk44
import FreezeTag.Arc8Chunk45
import FreezeTag.Arc8Chunk46
import FreezeTag.Arc8Chunk47
import FreezeTag.Arc8Chunk48
import FreezeTag.Arc8Chunk49
import FreezeTag.Arc8Chunk50

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q76 : List (List Nat × List Tok) := (Arc8E42 ++ Arc8E43 ++ Arc8E44 ++ Arc8E45 ++ Arc8E46 ++ Arc8E47 ++ Arc8E48 ++ Arc8E49 ++ Arc8E50).filter (fun e => e.1.head? == some 76)

theorem Arc8Q76_cover : covers (badSides Arc8P) (Arc8Q76.map Prod.fst) 8 7 [76] = true := by
  decide +kernel

theorem Arc8Q76_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q76 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E42_ok, Arc8E43_ok, Arc8E44_ok, Arc8E45_ok, Arc8E46_ok, Arc8E47_ok, Arc8E48_ok, Arc8E49_ok, Arc8E50_ok, Bool.and_self])

theorem Arc8Part76 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [76]) x)
    (hlev : ∀ l, 1 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q76_ok x hbox 7 [76] Arc8Q76_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
