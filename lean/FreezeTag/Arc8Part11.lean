import FreezeTag.LinCheckAt
import FreezeTag.Arc8Chunk10

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q11 : List (List Nat × List Tok) := (Arc8E10).filter (fun e => e.1.head? == some 11)

theorem Arc8Q11_cover : covers (badSides Arc8P) (Arc8Q11.map Prod.fst) 8 7 [11] = true := by
  decide +kernel

theorem Arc8Q11_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q11 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E10_ok, Bool.and_self])

theorem Arc8Part11 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [11]) x)
    (hlev : ∀ l, 1 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q11_ok x hbox 7 [11] Arc8Q11_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
