import FreezeTag.PropGSB7C0

/-! Statement `B7`: the skeleton tree and the union of its chunks. -/

namespace FreezeTag.PropG

def EB7 : List (DBox × List Nat) := ESB7C0

def skelB7 : List Nat := [6]

theorem skelB7_ok : checkTop stB7 pcsB7 rootBox skelB7 (EB7.map Prod.fst) = true := by decide +kernel

theorem EB7_ok : EB7.all (fun e => checkAt stB7 pcsB7 e.1 e.2) = true := ESB7C0_ok

end FreezeTag.PropG
