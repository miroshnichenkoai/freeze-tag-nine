import FreezeTag.LinCheckAt
import FreezeTag.Arc8Chunk10

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q17 : List (List Nat × List Tok) := (Arc8E10).filter (fun e => e.1.head? == some 17)

theorem Arc8Q17_cover : covers (badSides Arc8P) (Arc8Q17.map Prod.fst) 8 7 [17] = true := by
  decide +kernel

theorem Arc8Q17_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q17 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E10_ok, Bool.and_self])

theorem Arc8Part17 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [17]) x)
    (hlev : ∀ l, 1 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q17_ok x hbox 7 [17] Arc8Q17_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
