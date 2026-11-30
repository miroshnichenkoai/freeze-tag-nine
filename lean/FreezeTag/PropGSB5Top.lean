import FreezeTag.PropGSB5C0

/-! Statement `B5`: the skeleton tree and the union of its chunks. -/

namespace FreezeTag.PropG

def EB5 : List (DBox × List Nat) := ESB5C0

def skelB5 : List Nat := [6]

theorem skelB5_ok : checkTop stB5 pcsB5 rootBox skelB5 (EB5.map Prod.fst) = true := by decide +kernel

theorem EB5_ok : EB5.all (fun e => checkAt stB5 pcsB5 e.1 e.2) = true := ESB5C0_ok

end FreezeTag.PropG
