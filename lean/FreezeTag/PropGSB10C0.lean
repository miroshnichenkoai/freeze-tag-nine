import FreezeTag.PropGSB10

/-! Statement `B10`, chunk 0: 1 subtrees, 126 piece checks. -/

namespace FreezeTag.PropG

def ESB10C0 : List (DBox × List Nat) := [
(⟨0, 0, 0, 0, 0, 0, 0, 0⟩, [1,3,1,3,0,2,4,4,4,2,4,0,4,4,3,0,4,4,0,2,4,4,4,2,0,3,4,1,4,4,4,1,0,2,3,4,4,3,3,4,4,3,4,4,4,3,0,3,4,4,4,0,3,4,4,4,3,1,3,4,3,4,4,3,4,3,4,4,3,1,3,0,2,4,4,4,0,1,4,4,4,3,1,4,4,1,4,4,1,3,0,1,4,4,4,4,3,4,4])]

theorem ESB10C0_ok : ESB10C0.all (fun e => checkAt stB10 pcsB10 e.1 e.2) = true := by decide +kernel

end FreezeTag.PropG
