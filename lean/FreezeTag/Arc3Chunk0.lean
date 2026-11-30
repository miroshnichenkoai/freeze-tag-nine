import FreezeTag.Arc3Params

namespace FreezeTag.Arc

open FreezeTag.Lin

def Arc3E0 : List (List Nat × List Tok) := [
([], [Tok.split])]

theorem Arc3E0_ok : entriesOk (badSides Arc3P) (ub Arc3P) 3 (base Arc3P) Arc3E0 = true := by
  decide +kernel

end FreezeTag.Arc
