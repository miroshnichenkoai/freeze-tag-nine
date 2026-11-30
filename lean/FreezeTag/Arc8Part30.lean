import FreezeTag.LinCheckAt
import FreezeTag.Arc8Chunk24

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q30 : List (List Nat × List Tok) := (Arc8E24).filter (fun e => e.1.head? == some 30)

theorem Arc8Q30_cover : covers (badSides Arc8P) (Arc8Q30.map Prod.fst) 8 7 [30] = true := by
  decide +kernel

theorem Arc8Q30_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q30 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E24_ok, Bool.and_self])

theorem Arc8Part30 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [30]) x)
    (hlev : ∀ l, 1 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q30_ok x hbox 7 [30] Arc8Q30_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
