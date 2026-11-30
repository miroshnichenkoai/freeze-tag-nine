import FreezeTag.LinCheckAt
import FreezeTag.Arc8Chunk26

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q37 : List (List Nat × List Tok) := (Arc8E26).filter (fun e => e.1.head? == some 37)

theorem Arc8Q37_cover : covers (badSides Arc8P) (Arc8Q37.map Prod.fst) 8 7 [37] = true := by
  decide +kernel

theorem Arc8Q37_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q37 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E26_ok, Bool.and_self])

theorem Arc8Part37 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [37]) x)
    (hlev : ∀ l, 1 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q37_ok x hbox 7 [37] Arc8Q37_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
