import FreezeTag.PropGSB11

/-! Statement `B11`, chunk 0: 1 subtrees, 71 piece checks. -/

namespace FreezeTag.PropG

def ESB11C0 : List (DBox × List Nat) := [
(⟨0, 0, 0, 0, 0, 0, 0, 0⟩, [1,3,0,1,3,4,4,3,4,4,4,0,2,3,4,4,1,3,4,4,3,4,3,4,4,4,3,3,4,0,3,4,4,4,1,0,3,4,3,4,4,4,3,0,4,4,4])]

theorem ESB11C0_ok : ESB11C0.all (fun e => checkAt stB11 pcsB11 e.1 e.2) = true := by decide +kernel

end FreezeTag.PropG
