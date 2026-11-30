import FreezeTag.PropGSB4C0

/-! Statement `B4`: the skeleton tree and the union of its chunks. -/

namespace FreezeTag.PropG

def EB4 : List (DBox × List Nat) := ESB4C0

def skelB4 : List Nat := [6]

theorem skelB4_ok : checkTop stB4 pcsB4 rootBox skelB4 (EB4.map Prod.fst) = true := by decide +kernel

theorem EB4_ok : EB4.all (fun e => checkAt stB4 pcsB4 e.1 e.2) = true := ESB4C0_ok

end FreezeTag.PropG
