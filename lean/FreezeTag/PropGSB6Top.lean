import FreezeTag.PropGSB6C0

/-! Statement `B6`: the skeleton tree and the union of its chunks. -/

namespace FreezeTag.PropG

def EB6 : List (DBox × List Nat) := ESB6C0

def skelB6 : List Nat := [6]

theorem skelB6_ok : checkTop stB6 pcsB6 rootBox skelB6 (EB6.map Prod.fst) = true := by decide +kernel

theorem EB6_ok : EB6.all (fun e => checkAt stB6 pcsB6 e.1 e.2) = true := ESB6C0_ok

end FreezeTag.PropG
