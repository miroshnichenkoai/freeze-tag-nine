import FreezeTag.ChordGen

/-! Prints rows of the chord search as JSON lines, to compare with `checks/chord_exact.py`. -/

namespace FreezeTag.Chord
open FreezeTag.Lin

def rowJson (r : Row) : String :=
  "[[" ++ ",".intercalate (r.coef.map toString) ++ "]," ++ toString r.const ++ "," ++ (if r.strict then "1" else "0") ++ "]"

def sysJson (rs : List Row) : String := "[" ++ ",".intercalate (rs.map rowJson) ++ "]"

end FreezeTag.Chord

open FreezeTag.Chord in
def main (args : List String) : IO Unit := do
  match args.map String.toInt? with
  | [some n, some g1, some bh, some lo, some hi, some pt] =>
    let P : Params := ⟨n.toNat, g1, bh, lo, hi⟩
    IO.println ("{\"base\":" ++ sysJson (base P) ++ ",\"structs\":[" ++
      ",".intercalate ((structures P pt.toNat).map (fun s => "{\"side\":" ++ toString s.side ++ ",\"r\":" ++
        toString s.r ++ ",\"m\":" ++ toString s.m ++ ",\"rows\":" ++ sysJson s.rows ++ "}")) ++ "]}")
  | _ => throw (IO.userError "usage: chorddump n g1Low bHigh lamLo lamHi point (times 10000 except n, point)")
