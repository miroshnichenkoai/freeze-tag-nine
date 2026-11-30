import FreezeTag.LinCheckAt
import FreezeTag.Arc8Chunk313

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q109 : List (List Nat × List Tok) := (Arc8E313).filter (fun e => e.1.head? == some 109)

theorem Arc8Q109_cover : covers (badSides Arc8P) (Arc8Q109.map Prod.fst) 8 7 [109] = true := by
  decide +kernel

theorem Arc8Q109_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q109 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E313_ok, Bool.and_self])

theorem Arc8Part109 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [109]) x)
    (hlev : ∀ l, 1 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q109_ok x hbox 7 [109] Arc8Q109_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
