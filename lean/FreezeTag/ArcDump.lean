import FreezeTag.ArcGen

/-! Prints the base system and the bad-side systems of the arc search as JSON, for the certificate search. -/

namespace FreezeTag.Arc

open FreezeTag.Lin

def rowJson (r : Row) : String :=
  "[[" ++ ",".intercalate (r.coef.map toString) ++ "]," ++ toString r.const ++ "," ++ (if r.strict then "1" else "0") ++ "]"

def sysJson (rs : List Row) : String := "[" ++ ",".intercalate (rs.map rowJson) ++ "]"

def problemJson (P : Params) : String :=
  "{\"n\":" ++ toString P.n ++ ",\"ub\":[" ++ ",".intercalate ((ub P).map toString) ++ "],\"base\":" ++
  sysJson (base P) ++ ",\"opts\":[" ++
  ",".intercalate ((List.range P.n).map (fun i => "[" ++ ",".intercalate ((badSides P i).map sysJson) ++ "]")) ++ "]}"

end FreezeTag.Arc

open FreezeTag.Arc in
def main (args : List String) : IO Unit := do
  match args.map String.toInt? with
  | [some n, some g1, some bh, some ll, some lh] =>
    IO.println (problemJson ⟨n.toNat, g1, bh, ll, lh⟩)
  | _ => throw (IO.userError "usage: arcdump n g1Low betaHigh lamLow lamHigh (all times 10000 except n)")
