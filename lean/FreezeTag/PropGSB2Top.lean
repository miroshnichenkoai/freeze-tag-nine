import FreezeTag.PropGSB2C0
import FreezeTag.PropGSB2C1

/-! Statement `B2`: the skeleton tree and the union of its chunks. -/

namespace FreezeTag.PropG

def EB2 : List (DBox × List Nat) := ESB2C0 ++ ESB2C1

def skelB2 : List Nat := [1,6,6]

theorem skelB2_ok : checkTop stB2 pcsB2 rootBox skelB2 (EB2.map Prod.fst) = true := by decide +kernel

theorem EB2_ok : EB2.all (fun e => checkAt stB2 pcsB2 e.1 e.2) = true := by
  simp only [EB2, List.all_append, ESB2C0_ok, ESB2C1_ok, Bool.and_self]

end FreezeTag.PropG
