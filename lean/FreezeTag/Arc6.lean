import FreezeTag.LinCheck
import FreezeTag.Arc6Chunk0
import FreezeTag.Arc6Chunk1
import FreezeTag.Arc6Chunk2

/-! The arc search `Arc6`, split into 3 kernel-checked chunks. -/

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc6All : List (List Nat × List Tok) := Arc6E0 ++ Arc6E1 ++ Arc6E2

theorem Arc6_cover : covers (badSides Arc6P) (Arc6All.map Prod.fst) 6 6 [] = true := by
  decide +kernel

theorem Arc6_entries : entriesOk (badSides Arc6P) (ub Arc6P) 6 (base Arc6P) Arc6All = true := by
  simp only [Arc6All, entriesOk_append, Arc6E0_ok, Arc6E1_ok, Arc6E2_ok, Bool.and_self]

/-- No arc data satisfy the base system and a bad-side system at every point. -/
theorem Arc6_refute (x : ℕ → ℝ) (hbox : InBox (ub Arc6P) x) (hbase : AllHold (base Arc6P) x)
    (hopts : ∀ j < 6, ∃ o ∈ badSides Arc6P j, AllHold o x) : False :=
  refute_plan _ _ _ _ _ Arc6_entries Arc6_cover x hbox hbase hopts

end FreezeTag.Arc
