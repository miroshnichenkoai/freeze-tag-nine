import FreezeTag.PropGSB8C0

/-! Statement `B8`: the skeleton tree and the union of its chunks. -/

namespace FreezeTag.PropG

def EB8 : List (DBox × List Nat) := ESB8C0

def skelB8 : List Nat := [6]

theorem skelB8_ok : checkTop stB8 pcsB8 rootBox skelB8 (EB8.map Prod.fst) = true := by decide +kernel

theorem EB8_ok : EB8.all (fun e => checkAt stB8 pcsB8 e.1 e.2) = true := ESB8C0_ok

end FreezeTag.PropG
