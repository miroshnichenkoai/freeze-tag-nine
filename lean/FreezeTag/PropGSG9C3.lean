import FreezeTag.PropGSG9

/-! Statement `G9`, chunk 3: 1 subtrees, 76 piece checks. -/

namespace FreezeTag.PropG

def ESG9C3 : List (DBox × List Nat) := [
(⟨0, 1, 1, 1, 0, 0, 0, 1⟩, [3,0,3,1,4,1,4,1,3,0,4,4,4,0,3,1,4,0,4,4,4,4,1,4,4,4,1,0,3,3,4,4,2,1,4,0,4,4,0,1,4,4,4,4,1,0,3,4,0,2,4,1,4,4,4,4,0,3,4,1,0,4,4,0,4,4,4])]

theorem ESG9C3_ok : ESG9C3.all (fun e => checkAt stG9 pcsG9 e.1 e.2) = true := by decide +kernel

end FreezeTag.PropG
