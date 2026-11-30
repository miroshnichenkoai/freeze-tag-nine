import FreezeTag.PropGSB12

/-! Statement `B12`, chunk 0: 1 subtrees, 26 piece checks. -/

namespace FreezeTag.PropG

def ESB12C0 : List (DBox × List Nat) := [
(⟨0, 0, 0, 0, 0, 0, 0, 0⟩, [1,3,0,4,4,0,4,4,3,4,0,4,4])]

theorem ESB12C0_ok : ESB12C0.all (fun e => checkAt stB12 pcsB12 e.1 e.2) = true := by decide +kernel

end FreezeTag.PropG
