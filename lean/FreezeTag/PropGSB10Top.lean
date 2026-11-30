import FreezeTag.PropGSB10C0

/-! Statement `B10`: the skeleton tree and the union of its chunks. -/

namespace FreezeTag.PropG

def EB10 : List (DBox × List Nat) := ESB10C0

def skelB10 : List Nat := [6]

theorem skelB10_ok : checkTop stB10 pcsB10 rootBox skelB10 (EB10.map Prod.fst) = true := by decide +kernel

theorem EB10_ok : EB10.all (fun e => checkAt stB10 pcsB10 e.1 e.2) = true := ESB10C0_ok

end FreezeTag.PropG
