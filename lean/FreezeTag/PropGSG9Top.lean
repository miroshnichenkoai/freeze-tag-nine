import FreezeTag.PropGSG9C0
import FreezeTag.PropGSG9C1
import FreezeTag.PropGSG9C2
import FreezeTag.PropGSG9C3
import FreezeTag.PropGSG9C4
import FreezeTag.PropGSG9C5

/-! Statement `G9`: the skeleton tree and the union of its chunks. -/

namespace FreezeTag.PropG

def EG9 : List (DBox × List Nat) := ESG9C0 ++ ESG9C1 ++ ESG9C2 ++ ESG9C3 ++ ESG9C4 ++ ESG9C5

def skelG9 : List Nat := [0,1,3,6,0,2,6,1,6,6,6,3,6,1,6,6,6]

theorem skelG9_ok : checkTop stG9 pcsG9 rootBox skelG9 (EG9.map Prod.fst) = true := by decide +kernel

theorem EG9_ok : EG9.all (fun e => checkAt stG9 pcsG9 e.1 e.2) = true := by
  simp only [EG9, List.all_append, ESG9C0_ok, ESG9C1_ok, ESG9C2_ok, ESG9C3_ok, ESG9C4_ok, ESG9C5_ok, Bool.and_self]

end FreezeTag.PropG
