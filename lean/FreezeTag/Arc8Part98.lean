import FreezeTag.LinCheckAt
import FreezeTag.Arc8Chunk240
import FreezeTag.Arc8Chunk241
import FreezeTag.Arc8Chunk242
import FreezeTag.Arc8Chunk243
import FreezeTag.Arc8Chunk244
import FreezeTag.Arc8Chunk245
import FreezeTag.Arc8Chunk246
import FreezeTag.Arc8Chunk247
import FreezeTag.Arc8Chunk248
import FreezeTag.Arc8Chunk249

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q98 : List (List Nat × List Tok) := (Arc8E240 ++ Arc8E241 ++ Arc8E242 ++ Arc8E243 ++ Arc8E244 ++ Arc8E245 ++ Arc8E246 ++ Arc8E247 ++ Arc8E248 ++ Arc8E249).filter (fun e => e.1.head? == some 98)

theorem Arc8Q98_cover : covers (badSides Arc8P) (Arc8Q98.map Prod.fst) 8 7 [98] = true := by
  decide +kernel

theorem Arc8Q98_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q98 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E240_ok, Arc8E241_ok, Arc8E242_ok, Arc8E243_ok, Arc8E244_ok, Arc8E245_ok, Arc8E246_ok, Arc8E247_ok, Arc8E248_ok, Arc8E249_ok, Bool.and_self])

theorem Arc8Part98 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [98]) x)
    (hlev : ∀ l, 1 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q98_ok x hbox 7 [98] Arc8Q98_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
