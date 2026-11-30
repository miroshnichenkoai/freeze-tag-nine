import FreezeTag.ChordGen

/-! Prints, for each structure of one point, the walker rows `T_J > K` and the server rows for every `jw, k0`. -/

namespace FreezeTag.Chord
open FreezeTag.Lin

def rowJson (r : Row) : String :=
  "[[" ++ ",".intercalate (r.coef.map toString) ++ "]," ++ toString r.const ++ "," ++ (if r.strict then "1" else "0") ++ "]"

def sysJson (rs : List Row) : String := "[" ++ ",".intercalate (rs.map rowJson) ++ "]"

def structJson (P : Params) (i : Nat) (s : Struct) : String :=
  let ta := walkerTA P i s.A
  let T := walkerT P i s.A s.W
  let js := if s.A = [] then [s.m] else (List.range (s.m + 1)).filter (1 ≤ ·)
  let jrows := js.map (fun J => sysJson [ge (T.getD J Form.zero) (formK P) true])
  let srv := (List.range s.m).map (fun (jw : Nat) =>
    "[" ++ ",".intercalate ((List.range (s.m + 1)).map (fun (t : Nat) =>
      sysJson (serverLate P i s.A s.W ta jw (Int.ofNat t + Int.ofNat jw - 1)))) ++ "]")
  "{\"J\":[" ++ ",".intercalate jrows ++ "],\"srv\":[" ++ ",".intercalate srv ++ "]}"

end FreezeTag.Chord

open FreezeTag.Chord in
def main (args : List String) : IO Unit := do
  match args.map String.toInt? with
  | [some n, some g1, some bh, some lo, some hi, some pt] =>
    let P : Params := ⟨n.toNat, g1, bh, lo, hi⟩
    IO.println ("[" ++ ",".intercalate ((structures P pt.toNat).map (structJson P pt.toNat)) ++ "]")
  | _ => throw (IO.userError "usage")
