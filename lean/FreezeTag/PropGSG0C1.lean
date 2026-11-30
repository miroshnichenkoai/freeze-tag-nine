import FreezeTag.PropGSG0

/-! Statement `G0`, chunk 1: 2 subtrees, 120 piece checks. -/

namespace FreezeTag.PropG

def ESG0C1 : List (DBox × List Nat) := [
(⟨0, 1, 1, 1, 0, 0, 0, 0⟩, [3,3,3,1,0,4,4,1,0,4,4,0,1,4,0,4,4,4,0,4,4,1,0,3,4,4,4,0,3,4,4,4,1,3,0,3,1,4,4,1,3,4,4,3,4,4,4,0,3,1,3,4,4,4,4,4,3,0,1,3,4,4,3,4,4,4,3,0,4,4,1,0,4,4,0,1,0,4,4,0,4,4,4]),
(⟨1, 1, 0, 0, 0, 0, 0, 0⟩, [1,4,4])]

theorem ESG0C1_ok : ESG0C1.all (fun e => checkAt stG0 pcsG0 e.1 e.2) = true := by decide +kernel

end FreezeTag.PropG
