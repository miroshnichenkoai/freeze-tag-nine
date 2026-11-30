import FreezeTag.PropGSG0

/-! Statement `G0`, chunk 0: 1 subtrees, 98 piece checks. -/

namespace FreezeTag.PropG

def ESG0C0 : List (DBox × List Nat) := [
(⟨0, 1, 0, 1, 0, 0, 0, 0⟩, [3,3,2,0,4,4,0,4,4,0,2,4,4,4,0,2,3,3,4,4,1,4,4,1,3,2,4,3,4,4,2,3,4,4,0,4,4,3,3,4,3,4,4,3,3,4,4,0,4,4,4])]

theorem ESG0C0_ok : ESG0C0.all (fun e => checkAt stG0 pcsG0 e.1 e.2) = true := by decide +kernel

end FreezeTag.PropG
