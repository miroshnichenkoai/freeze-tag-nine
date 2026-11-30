import FreezeTag.LinCheck
import FreezeTag.Arc3Chunk0

/-! The arc search `Arc3`, split into 1 kernel-checked chunks. -/

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc3All : List (List Nat × List Tok) := Arc3E0

theorem Arc3_cover : covers (badSides Arc3P) (Arc3All.map Prod.fst) 3 3 [] = true := by
  decide +kernel

theorem Arc3_entries : entriesOk (badSides Arc3P) (ub Arc3P) 3 (base Arc3P) Arc3All = true := by
  simp only [Arc3All, entriesOk_append, Arc3E0_ok, Bool.and_self]

/-- No arc data satisfy the base system and a bad-side system at every point. -/
theorem Arc3_refute (x : ℕ → ℝ) (hbox : InBox (ub Arc3P) x) (hbase : AllHold (base Arc3P) x)
    (hopts : ∀ j < 3, ∃ o ∈ badSides Arc3P j, AllHold o x) : False :=
  refute_plan _ _ _ _ _ Arc3_entries Arc3_cover x hbox hbase hopts

end FreezeTag.Arc
