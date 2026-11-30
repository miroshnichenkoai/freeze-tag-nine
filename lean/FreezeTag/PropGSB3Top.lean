import FreezeTag.PropGSB3C0

/-! Statement `B3`: the skeleton tree and the union of its chunks. -/

namespace FreezeTag.PropG

def EB3 : List (DBox × List Nat) := ESB3C0

def skelB3 : List Nat := [6]

theorem skelB3_ok : checkTop stB3 pcsB3 rootBox skelB3 (EB3.map Prod.fst) = true := by decide +kernel

theorem EB3_ok : EB3.all (fun e => checkAt stB3 pcsB3 e.1 e.2) = true := ESB3C0_ok

end FreezeTag.PropG
