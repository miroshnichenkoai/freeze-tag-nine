import FreezeTag.LinCheck
import FreezeTag.Arc4Chunk0

/-! The arc search `Arc4`, split into 1 kernel-checked chunks. -/

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc4All : List (List Nat × List Tok) := Arc4E0

theorem Arc4_cover : covers (badSides Arc4P) (Arc4All.map Prod.fst) 4 4 [] = true := by
  decide +kernel

theorem Arc4_entries : entriesOk (badSides Arc4P) (ub Arc4P) 4 (base Arc4P) Arc4All = true := by
  simp only [Arc4All, entriesOk_append, Arc4E0_ok, Bool.and_self]

/-- No arc data satisfy the base system and a bad-side system at every point. -/
theorem Arc4_refute (x : ℕ → ℝ) (hbox : InBox (ub Arc4P) x) (hbase : AllHold (base Arc4P) x)
    (hopts : ∀ j < 4, ∃ o ∈ badSides Arc4P j, AllHold o x) : False :=
  refute_plan _ _ _ _ _ Arc4_entries Arc4_cover x hbox hbase hopts

end FreezeTag.Arc
