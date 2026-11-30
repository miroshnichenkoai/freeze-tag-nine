import FreezeTag.LinCheckAt
import FreezeTag.Arc8Chunk238
import FreezeTag.Arc8Chunk239
import FreezeTag.Arc8Chunk240

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q97 : List (List Nat × List Tok) := (Arc8E238 ++ Arc8E239 ++ Arc8E240).filter (fun e => e.1.head? == some 97)

theorem Arc8Q97_cover : covers (badSides Arc8P) (Arc8Q97.map Prod.fst) 8 7 [97] = true := by
  decide +kernel

theorem Arc8Q97_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q97 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E238_ok, Arc8E239_ok, Arc8E240_ok, Bool.and_self])

theorem Arc8Part97 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [97]) x)
    (hlev : ∀ l, 1 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q97_ok x hbox 7 [97] Arc8Q97_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
