import FreezeTag.PropGSB12C0

/-! Statement `B12`: the skeleton tree and the union of its chunks. -/

namespace FreezeTag.PropG

def EB12 : List (DBox × List Nat) := ESB12C0

def skelB12 : List Nat := [6]

theorem skelB12_ok : checkTop stB12 pcsB12 rootBox skelB12 (EB12.map Prod.fst) = true := by decide +kernel

theorem EB12_ok : EB12.all (fun e => checkAt stB12 pcsB12 e.1 e.2) = true := ESB12C0_ok

end FreezeTag.PropG
