import FreezeTag.LinCheckAt
import FreezeTag.Arc8Chunk88
import FreezeTag.Arc8Chunk89
import FreezeTag.Arc8Chunk90
import FreezeTag.Arc8Chunk91
import FreezeTag.Arc8Chunk92
import FreezeTag.Arc8Chunk93
import FreezeTag.Arc8Chunk94
import FreezeTag.Arc8Chunk95
import FreezeTag.Arc8Chunk96
import FreezeTag.Arc8Chunk97
import FreezeTag.Arc8Chunk98

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc8Q81 : List (List Nat × List Tok) := (Arc8E88 ++ Arc8E89 ++ Arc8E90 ++ Arc8E91 ++ Arc8E92 ++ Arc8E93 ++ Arc8E94 ++ Arc8E95 ++ Arc8E96 ++ Arc8E97 ++ Arc8E98).filter (fun e => e.1.head? == some 81)

theorem Arc8Q81_cover : covers (badSides Arc8P) (Arc8Q81.map Prod.fst) 8 7 [81] = true := by
  decide +kernel

theorem Arc8Q81_ok : entriesOk (badSides Arc8P) (ub Arc8P) 8 (base Arc8P) Arc8Q81 = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, Arc8E88_ok, Arc8E89_ok, Arc8E90_ok, Arc8E91_ok, Arc8E92_ok, Arc8E93_ok, Arc8E94_ok, Arc8E95_ok, Arc8E96_ok, Arc8E97_ok, Arc8E98_ok, Bool.and_self])

theorem Arc8Part81 (x : ℕ → ℝ) (hbox : InBox (ub Arc8P) x)
    (hx : AllHold (nodeCons (badSides Arc8P) (base Arc8P) [81]) x)
    (hlev : ∀ l, 1 ≤ l → l < 8 → ∃ o ∈ badSides Arc8P l, AllHold o x) : False :=
  refute_at _ _ 8 _ _ Arc8Q81_ok x hbox 7 [81] Arc8Q81_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
