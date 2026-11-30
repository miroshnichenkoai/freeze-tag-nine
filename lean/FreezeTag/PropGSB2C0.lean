import FreezeTag.PropGSB2

/-! Statement `B2`, chunk 0: 1 subtrees, 84 piece checks. -/

namespace FreezeTag.PropG

def ESB2C0 : List (DBox × List Nat) := [
(⟨0, 0, 0, 1, 0, 0, 0, 0⟩, [3,2,3,4,4,3,1,4,4,3,4,4,2,3,3,4,4,3,4,1,4,4,1,2,3,4,4,3,3,4,3,4,4,3,3,4,4,1,4,4,3,3,3,4,1,4,4,3,1,4,4,3,1,4,4,4,3,3,1,4,3,4,4,1,4,4,3,1,4,4,4])]

theorem ESB2C0_ok : ESB2C0.all (fun e => checkAt stB2 pcsB2 e.1 e.2) = true := by decide +kernel

end FreezeTag.PropG
