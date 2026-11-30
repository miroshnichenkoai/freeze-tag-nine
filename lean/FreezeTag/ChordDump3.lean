import FreezeTag.ChordGen

/-! Prints the combinatorial order and the level-2 rows for chosen sides given on the command line. -/

namespace FreezeTag.Chord
open FreezeTag.Lin

def rowJson (r : Row) : String :=
  "[[" ++ ",".intercalate (r.coef.map toString) ++ "]," ++ toString r.const ++ "," ++ (if r.strict then "1" else "0") ++ "]"

end FreezeTag.Chord

open FreezeTag.Chord in
def main (args : List String) : IO Unit := do
  let nums := args.filterMap String.toNat?
  let P : Params := ⟨9, 900, 7470, 28284, 28400⟩
  let chosen := (List.range 9).map (fun i => (nums.getD (3 * i) 0, nums.getD (3 * i + 1) 0, nums.getD (3 * i + 2) 0))
  match combOrder P chosen with
  | none => IO.println "{\"order\":null}"
  | some ord =>
    match fullOrderRows P ord with
    | none => IO.println ("{\"order\":[" ++ ",".intercalate (ord.map toString) ++ "],\"rows\":null}")
    | some rows => IO.println ("{\"order\":[" ++ ",".intercalate (ord.map toString) ++ "],\"rows\":[" ++
        ",".intercalate (rows.map rowJson) ++ "]}")
