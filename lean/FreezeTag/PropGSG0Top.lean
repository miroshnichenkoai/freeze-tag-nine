import FreezeTag.PropGSG0C0
import FreezeTag.PropGSG0C1

/-! Statement `G0`: the skeleton tree and the union of its chunks. -/

namespace FreezeTag.PropG

def EG0 : List (DBox × List Nat) := ESG0C0 ++ ESG0C1

def skelG0 : List Nat := [0,1,6,6,6]

theorem skelG0_ok : checkTop stG0 pcsG0 rootBox skelG0 (EG0.map Prod.fst) = true := by decide +kernel

theorem EG0_ok : EG0.all (fun e => checkAt stG0 pcsG0 e.1 e.2) = true := by
  simp only [EG0, List.all_append, ESG0C0_ok, ESG0C1_ok, Bool.and_self]

end FreezeTag.PropG
