import FreezeTag.Arc4Params

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc4E0 : List (List Nat × List Tok) := [
([], [Tok.split])]

theorem Arc4E0_ok : entriesOk (badSides Arc4P) (ub Arc4P) 4 (base Arc4P) Arc4E0 = true := by
  decide +kernel

end FreezeTag.Arc
