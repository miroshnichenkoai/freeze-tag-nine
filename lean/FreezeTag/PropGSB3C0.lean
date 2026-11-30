import FreezeTag.PropGSB3

/-! Statement `B3`, chunk 0: 1 subtrees, 150 piece checks. -/

namespace FreezeTag.PropG

def ESB3C0 : List (DBox × List Nat) := [
(⟨0, 0, 0, 0, 0, 0, 0, 0⟩, [1,3,2,3,4,4,3,1,4,4,3,4,4,2,3,3,4,4,3,4,1,4,4,1,2,3,4,4,3,3,4,3,4,4,3,3,4,4,1,4,4,3,3,3,4,1,4,4,3,1,4,4,3,1,4,4,4,3,3,1,4,3,4,4,1,4,4,3,1,4,4,4,3,1,3,4,3,4,4,3,4,1,3,4,4,2,4,4,1,3,3,2,4,1,3,4,4,4,1,2,4,3,4,1,4,4,2,4,3,4,4,1,3,2,4,3,4,4,4,3,2,4,4,4,1,3,3,4,1,2,4,4,4,1,3,4,4,4,1,3,3,4,4,4,1,3,3,4,4,4,3,4,4])]

theorem ESB3C0_ok : ESB3C0.all (fun e => checkAt stB3 pcsB3 e.1 e.2) = true := by decide +kernel

end FreezeTag.PropG
