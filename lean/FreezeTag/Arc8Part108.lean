import FreezeTag.LinCheckAt
import FreezeTag.Arc8Chunk306
import FreezeTag.Arc8Chunk307
import FreezeTag.Arc8Chunk308
import FreezeTag.Arc8Chunk309
import FreezeTag.Arc8Chunk310
import FreezeTag.Arc8Chunk311
import FreezeTag.Arc8Chunk312
import FreezeTag.Arc8Chunk313

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q108 : List (List Nat × List Tok) := (Arc8E306 ++ Arc8E307 ++ Arc8E308 ++ Arc8E309 ++ Arc8E310 ++ Arc8E311 ++ Arc8E312 ++ Arc8E313).filter (fun e => e.1.head? == some 108)

theorem Arc8Q108_cover : covers (badSides Arc8P) (Arc8Q108.map Prod.fst) 8 7 [108] = true := by
  decide +kernel

theorem Arc8Q108_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q108 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E306_ok, Arc8E307_ok, Arc8E308_ok, Arc8E309_ok, Arc8E310_ok, Arc8E311_ok, Arc8E312_ok, Arc8E313_ok, Bool.and_self])

theorem Arc8Part108 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [108]) x)
    (hlev : ∀ l, 1 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q108_ok x hbox 7 [108] Arc8Q108_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
