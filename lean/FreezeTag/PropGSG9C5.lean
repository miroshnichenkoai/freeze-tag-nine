import FreezeTag.PropGSG9

/-! Statement `G9`, chunk 5: 2 subtrees, 113 piece checks. -/

namespace FreezeTag.PropG

def ESG9C5 : List (DBox × List Nat) := [
(⟨0, 1, 3, 2, 0, 0, 1, 1⟩, [3,0,1,3,1,3,2,0,4,4,0,1,4,4,4,0,2,4,1,3,4,4,4,4,3,1,0,4,4,0,4,4,0,2,4,4,4,1,3,0,2,4,1,3,4,4,4,4,0,4,4,3,0,4,4,4,3,1,1,3,0,4,4,0,4,4,0,4,4,1,0,4,4,0,4,4,1,3,1,0,4,4,4,4,0,4,4,4,3,0,1,3,4,4,4,4,0,1,1,4,0,4,4,1,0,4,4,0,1,4,3,4,1,4,0,4,4,4,4]),
(⟨1, 1, 0, 0, 0, 0, 0, 0⟩, [1,4,4])]

theorem ESG9C5_ok : ESG9C5.all (fun e => checkAt stG9 pcsG9 e.1 e.2) = true := by decide +kernel

end FreezeTag.PropG
