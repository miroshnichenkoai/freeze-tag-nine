import FreezeTag.PropGSB9C0

/-! Statement `B9`: the skeleton tree and the union of its chunks. -/

namespace FreezeTag.PropG

def EB9 : List (DBox × List Nat) := ESB9C0

def skelB9 : List Nat := [6]

theorem skelB9_ok : checkTop stB9 pcsB9 rootBox skelB9 (EB9.map Prod.fst) = true := by decide +kernel

theorem EB9_ok : EB9.all (fun e => checkAt stB9 pcsB9 e.1 e.2) = true := ESB9C0_ok

end FreezeTag.PropG
