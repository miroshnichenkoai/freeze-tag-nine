import FreezeTag.PropGSB1

/-! Statement `B1`, chunk 0: 1 subtrees, 84 piece checks. -/

namespace FreezeTag.PropG

def ESB1C0 : List (DBox × List Nat) := [
(⟨0, 0, 0, 1, 0, 0, 0, 0⟩, [3,2,3,4,4,3,1,4,4,3,4,4,2,3,3,4,4,3,4,1,4,4,1,2,3,4,4,3,3,4,3,4,4,3,3,4,4,1,4,4,3,3,3,4,1,4,4,3,1,4,4,3,1,4,4,4,3,3,1,4,3,4,4,1,4,4,3,1,4,4,4])]

theorem ESB1C0_ok : ESB1C0.all (fun e => checkAt stB1 pcsB1 e.1 e.2) = true := by decide +kernel

end FreezeTag.PropG
