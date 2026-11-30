import FreezeTag.PropGSB11C0

/-! Statement `B11`: the skeleton tree and the union of its chunks. -/

namespace FreezeTag.PropG

def EB11 : List (DBox × List Nat) := ESB11C0

def skelB11 : List Nat := [6]

theorem skelB11_ok : checkTop stB11 pcsB11 rootBox skelB11 (EB11.map Prod.fst) = true := by decide +kernel

theorem EB11_ok : EB11.all (fun e => checkAt stB11 pcsB11 e.1 e.2) = true := ESB11C0_ok

end FreezeTag.PropG
