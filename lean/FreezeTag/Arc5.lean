import FreezeTag.LinCheck
import FreezeTag.Arc5Chunk0

/-! The arc search `Arc5`, split into 1 kernel-checked chunks. -/

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc5All : List (List Nat × List Tok) := Arc5E0

theorem Arc5_cover : covers (badSides Arc5P) (Arc5All.map Prod.fst) 5 5 [] = true := by
  decide +kernel

theorem Arc5_entries : entriesOk (badSides Arc5P) (ub Arc5P) 5 (base Arc5P) Arc5All = true := by
  simp only [Arc5All, entriesOk_append, Arc5E0_ok, Bool.and_self]

/-- No arc data satisfy the base system and a bad-side system at every point. -/
theorem Arc5_refute (x : ℕ → ℝ) (hbox : InBox (ub Arc5P) x) (hbase : AllHold (base Arc5P) x)
    (hopts : ∀ j < 5, ∃ o ∈ badSides Arc5P j, AllHold o x) : False :=
  refute_plan _ _ _ _ _ Arc5_entries Arc5_cover x hbox hbase hopts

end FreezeTag.Arc
