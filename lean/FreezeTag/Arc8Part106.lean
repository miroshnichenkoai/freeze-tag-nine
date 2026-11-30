import FreezeTag.LinCheckAt
import FreezeTag.Arc8Chunk265
import FreezeTag.Arc8Chunk266
import FreezeTag.Arc8Chunk267
import FreezeTag.Arc8Chunk268
import FreezeTag.Arc8Chunk269
import FreezeTag.Arc8Chunk270
import FreezeTag.Arc8Chunk271
import FreezeTag.Arc8Chunk272

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q106 : List (List Nat × List Tok) := (Arc8E265 ++ Arc8E266 ++ Arc8E267 ++ Arc8E268 ++ Arc8E269 ++ Arc8E270 ++ Arc8E271 ++ Arc8E272).filter (fun e => e.1.head? == some 106)

theorem Arc8Q106_cover : covers (badSides Arc8P) (Arc8Q106.map Prod.fst) 8 7 [106] = true := by
  decide +kernel

theorem Arc8Q106_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q106 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E265_ok, Arc8E266_ok, Arc8E267_ok, Arc8E268_ok, Arc8E269_ok, Arc8E270_ok, Arc8E271_ok, Arc8E272_ok, Bool.and_self])

theorem Arc8Part106 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [106]) x)
    (hlev : ∀ l, 1 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q106_ok x hbox 7 [106] Arc8Q106_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
