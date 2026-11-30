import FreezeTag.PropGSG9

/-! Statement `G9`, chunk 1: 1 subtrees, 122 piece checks. -/

namespace FreezeTag.PropG

def ESG9C1 : List (DBox × List Nat) := [
(⟨0, 2, 0, 2, 1, 1, 1, 1⟩, [3,3,2,4,0,4,4,2,0,3,4,4,4,0,1,4,3,4,0,4,4,4,0,2,3,4,1,3,4,4,4,1,3,3,0,4,4,0,4,4,3,0,4,4,4,3,3,3,0,4,4,0,4,4,3,0,4,4,0,4,4,3,0,4,4,4,4])]

theorem ESG9C1_ok : ESG9C1.all (fun e => checkAt stG9 pcsG9 e.1 e.2) = true := by decide +kernel

end FreezeTag.PropG
