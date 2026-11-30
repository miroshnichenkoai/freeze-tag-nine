import FreezeTag.PropGSB6

/-! Statement `B6`, chunk 0: 1 subtrees, 131 piece checks. -/

namespace FreezeTag.PropG

def ESB6C0 : List (DBox × List Nat) := [
(⟨0, 0, 0, 0, 0, 0, 0, 0⟩, [1,3,3,1,4,4,2,4,4,2,3,3,4,4,3,4,1,4,4,1,2,3,4,4,3,3,4,3,4,4,3,3,4,4,1,4,4,3,3,3,4,4,3,1,4,4,1,4,4,3,3,1,4,4,1,4,4,3,4,4,3,1,3,4,3,4,4,3,4,1,3,4,4,3,4,4,1,3,3,2,4,1,3,4,4,4,1,2,4,3,4,4,2,4,3,4,4,1,3,2,4,3,4,4,4,3,4,4,1,3,3,4,1,2,4,4,4,3,4,4,3,1,3,4,4,1,3,4,4,4,4])]

theorem ESB6C0_ok : ESB6C0.all (fun e => checkAt stB6 pcsB6 e.1 e.2) = true := by decide +kernel

end FreezeTag.PropG
