import FreezeTag.PropGSB1C0
import FreezeTag.PropGSB1C1

/-! Statement `B1`: the skeleton tree and the union of its chunks. -/

namespace FreezeTag.PropG

def EB1 : List (DBox × List Nat) := ESB1C0 ++ ESB1C1

def skelB1 : List Nat := [1,6,6]

theorem skelB1_ok : checkTop stB1 pcsB1 rootBox skelB1 (EB1.map Prod.fst) = true := by decide +kernel

theorem EB1_ok : EB1.all (fun e => checkAt stB1 pcsB1 e.1 e.2) = true := by
  simp only [EB1, List.all_append, ESB1C0_ok, ESB1C1_ok, Bool.and_self]

end FreezeTag.PropG
