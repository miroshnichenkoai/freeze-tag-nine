import FreezeTag.PropGSB4

/-! Statement `B4`, chunk 0: 1 subtrees, 148 piece checks. -/

namespace FreezeTag.PropG

def ESB4C0 : List (DBox × List Nat) := [
(⟨0, 0, 0, 0, 0, 0, 0, 0⟩, [1,3,2,3,4,4,3,1,4,4,3,4,4,2,3,3,4,4,3,4,1,4,4,1,2,3,4,4,3,3,4,3,4,4,3,3,4,4,1,4,4,3,3,3,4,1,4,4,3,1,4,4,1,4,4,3,3,1,4,3,4,4,1,4,4,3,1,4,4,4,3,1,3,4,3,4,4,3,4,1,3,4,4,1,3,4,4,4,1,3,3,2,4,1,3,4,4,4,1,2,4,3,4,1,4,4,2,4,3,4,4,1,3,2,4,3,4,4,4,3,2,4,4,4,1,3,3,4,1,2,4,4,4,1,4,4,1,3,3,4,4,4,1,3,3,4,4,4,3,4,4])]

theorem ESB4C0_ok : ESB4C0.all (fun e => checkAt stB4 pcsB4 e.1 e.2) = true := by decide +kernel

end FreezeTag.PropG
