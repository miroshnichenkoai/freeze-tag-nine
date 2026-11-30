import FreezeTag.PropGSB7

/-! Statement `B7`, chunk 0: 1 subtrees, 118 piece checks. -/

namespace FreezeTag.PropG

def ESB7C0 : List (DBox × List Nat) := [
(⟨0, 0, 0, 0, 0, 0, 0, 0⟩, [1,3,3,1,4,4,2,4,4,2,3,3,4,4,1,4,4,1,2,3,4,4,3,3,4,3,4,4,3,3,4,4,4,3,3,3,4,4,3,1,4,4,1,4,4,3,3,4,1,4,4,3,4,4,3,1,3,4,3,4,4,3,4,3,4,4,3,1,3,1,2,4,4,2,4,4,1,2,4,3,4,4,2,4,3,4,4,1,3,4,1,4,4,1,3,4,4,3,4,4,1,3,1,3,4,4,4,4,1,3,4,4,4])]

theorem ESB7C0_ok : ESB7C0.all (fun e => checkAt stB7 pcsB7 e.1 e.2) = true := by decide +kernel

end FreezeTag.PropG
