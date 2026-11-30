import FreezeTag.PropGSB9

/-! Statement `B9`, chunk 0: 1 subtrees, 145 piece checks. -/

namespace FreezeTag.PropG

def ESB9C0 : List (DBox × List Nat) := [
(⟨0, 0, 0, 0, 0, 0, 0, 0⟩, [1,3,3,1,2,4,4,3,4,4,2,4,1,2,4,4,4,2,1,3,4,0,4,4,3,4,4,1,0,2,3,4,4,3,3,4,3,4,4,3,3,4,4,4,4,3,3,0,3,4,4,4,0,3,1,4,4,4,4,0,3,3,4,4,3,4,4,4,3,1,3,4,3,4,4,3,4,3,4,1,4,4,3,1,3,2,4,1,3,4,4,4,1,2,4,3,4,4,3,4,4,1,3,4,4,3,4,4,1,3,1,0,3,4,4,4,4,4,3,4,4])]

theorem ESB9C0_ok : ESB9C0.all (fun e => checkAt stB9 pcsB9 e.1 e.2) = true := by decide +kernel

end FreezeTag.PropG
