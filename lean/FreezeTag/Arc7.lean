import FreezeTag.LinCheck
import FreezeTag.Arc7Chunk0
import FreezeTag.Arc7Chunk1
import FreezeTag.Arc7Chunk2
import FreezeTag.Arc7Chunk3
import FreezeTag.Arc7Chunk4
import FreezeTag.Arc7Chunk5
import FreezeTag.Arc7Chunk6
import FreezeTag.Arc7Chunk7
import FreezeTag.Arc7Chunk8
import FreezeTag.Arc7Chunk9
import FreezeTag.Arc7Chunk10
import FreezeTag.Arc7Chunk11
import FreezeTag.Arc7Chunk12
import FreezeTag.Arc7Chunk13
import FreezeTag.Arc7Chunk14
import FreezeTag.Arc7Chunk15
import FreezeTag.Arc7Chunk16
import FreezeTag.Arc7Chunk17
import FreezeTag.Arc7Chunk18
import FreezeTag.Arc7Chunk19
import FreezeTag.Arc7Chunk20
import FreezeTag.Arc7Chunk21
import FreezeTag.Arc7Chunk22
import FreezeTag.Arc7Chunk23
import FreezeTag.Arc7Chunk24
import FreezeTag.Arc7Chunk25
import FreezeTag.Arc7Chunk26
import FreezeTag.Arc7Chunk27
import FreezeTag.Arc7Chunk28

/-! The arc search `Arc7`, split into 29 kernel-checked chunks. -/

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc7All : List (List Nat × List Tok) := Arc7E0 ++ Arc7E1 ++ Arc7E2 ++ Arc7E3 ++ Arc7E4 ++ Arc7E5 ++ Arc7E6 ++ Arc7E7 ++ Arc7E8 ++ Arc7E9 ++ Arc7E10 ++ Arc7E11 ++ Arc7E12 ++ Arc7E13 ++ Arc7E14 ++ Arc7E15 ++ Arc7E16 ++ Arc7E17 ++ Arc7E18 ++ Arc7E19 ++ Arc7E20 ++ Arc7E21 ++ Arc7E22 ++ Arc7E23 ++ Arc7E24 ++ Arc7E25 ++ Arc7E26 ++ Arc7E27 ++ Arc7E28

theorem Arc7_cover : covers (badSides Arc7P) (Arc7All.map Prod.fst) 7 7 [] = true := by
  decide +kernel

theorem Arc7_entries : entriesOk (badSides Arc7P) (ub Arc7P) 7 (base Arc7P) Arc7All = true := by
  simp only [Arc7All, entriesOk_append, Arc7E0_ok, Arc7E1_ok, Arc7E2_ok, Arc7E3_ok, Arc7E4_ok, Arc7E5_ok, Arc7E6_ok, Arc7E7_ok, Arc7E8_ok, Arc7E9_ok, Arc7E10_ok, Arc7E11_ok, Arc7E12_ok, Arc7E13_ok, Arc7E14_ok, Arc7E15_ok, Arc7E16_ok, Arc7E17_ok, Arc7E18_ok, Arc7E19_ok, Arc7E20_ok, Arc7E21_ok, Arc7E22_ok, Arc7E23_ok, Arc7E24_ok, Arc7E25_ok, Arc7E26_ok, Arc7E27_ok, Arc7E28_ok, Bool.and_self]

/-- No arc data satisfy the base system and a bad-side system at every point. -/
theorem Arc7_refute (x : ℕ → ℝ) (hbox : InBox (ub Arc7P) x) (hbase : AllHold (base Arc7P) x)
    (hopts : ∀ j < 7, ∃ o ∈ badSides Arc7P j, AllHold o x) : False :=
  refute_plan _ _ _ _ _ Arc7_entries Arc7_cover x hbox hbase hopts

end FreezeTag.Arc
