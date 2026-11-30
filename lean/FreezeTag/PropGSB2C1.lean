import FreezeTag.PropGSB2

/-! Statement `B2`, chunk 1: 1 subtrees, 74 piece checks. -/

namespace FreezeTag.PropG

def ESB2C1 : List (DBox × List Nat) := [
(⟨0, 0, 1, 1, 0, 0, 0, 0⟩, [3,1,3,4,3,4,4,3,1,4,4,1,3,4,4,2,4,4,1,3,3,2,4,1,3,4,4,4,1,2,4,3,4,3,4,4,2,4,3,4,4,1,3,2,4,3,4,4,4,3,2,4,4,4,1,3,3,4,2,4,1,4,4,1,3,4,4,4,1,3,3,4,4,4,1,3,3,4,4,4,3,4,4])]

theorem ESB2C1_ok : ESB2C1.all (fun e => checkAt stB2 pcsB2 e.1 e.2) = true := by decide +kernel

end FreezeTag.PropG
