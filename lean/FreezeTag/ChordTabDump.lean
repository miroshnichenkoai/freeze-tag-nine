import FreezeTag.ChordTab2

/-! Prints the tables of `ChordTab` as Lean source: `base <bin args>` or `point <i>`. -/

namespace FreezeTag.Chord
open FreezeTag.Lin

def srowLean (r : SRow) : String :=
  "⟨[" ++ ",".intercalate (r.coef.map (fun kc => "(" ++ toString kc.1 ++ "," ++ toString kc.2 ++ ")")) ++ "]," ++
    toString r.const ++ "," ++ (if r.strict then "true" else "false") ++ "⟩"

def rowsLean (rs : List Row) : String := "[" ++ ",".intercalate (rs.map (fun r => srowLean (toSparse r))) ++ "]"

def listLean (xs : List String) : String := "[" ++ ",\n".intercalate xs ++ "]"

def pointLean (P : Params) (i : Nat) : String :=
  let ss := structures P i
  let info := listLean (ss.map (fun s => "(" ++ toString s.side ++ "," ++ toString s.r ++ "," ++ toString s.m ++ ")"))
  let srows := listLean (ss.map (fun s => rowsLean s.rows))
  let jrows := listLean (ss.map (fun s =>
    let T := walkerT P i s.A s.W
    listLean ((jList s).map (fun J => rowsLean [ge (T.getD J Form.zero) (formK P) true]))))
  let srv := listLean (ss.map (fun s =>
    let ta := walkerTA P i s.A
    listLean ((List.range s.m).map (fun jw =>
      listLean ((k0List s jw).map (fun k0 => rowsLean (serverLate P i s.A s.W ta jw k0)))))))
  "def info" ++ toString i ++ " : List (Nat × Nat × Nat) := " ++ info ++ "\n\n" ++
  "def srows" ++ toString i ++ " : List (List SRow) := " ++ srows ++ "\n\n" ++
  "def jrows" ++ toString i ++ " : List (List (List SRow)) := " ++ jrows ++ "\n\n" ++
  "def srv" ++ toString i ++ " : List (List (List (List SRow))) := " ++ srv ++ "\n"

/-- `b` of a structure: points at counterclockwise offset below `L`. -/
def bOf (P : Params) (s : Struct) : Nat := if s.side = 0 then s.r + s.m else P.n - 1 - (s.r + s.m)

def groupsLean (P : Params) (i : Nat) : String :=
  let ss := structures P i
  let idx := (List.range ss.length)
  let dflt : Struct := ⟨0, 0, 0, [], [], []⟩
  let grp := fun b => idx.filter (fun t => bOf P (ss.getD t dflt) == b)
  let rowsOf := fun t => ((ss.getD t dflt).rows.map toSparse)
  let inter := fun b =>
    match grp b with
    | [] => []
    | t0 :: rest => (rowsOf t0).filter (fun r => rest.all (fun t => (rowsOf t).contains r))
  let groups := listLean ((List.range P.n).map (fun b => "[" ++ ",".intercalate ((grp b).map toString) ++ "]"))
  let grows := listLean ((List.range P.n).map (fun b => "[" ++ ",".intercalate ((inter b).map srowLean) ++ "]"))
  "def groups" ++ toString i ++ " : List (List Nat) := " ++ groups ++ "\n\n" ++
  "def grows" ++ toString i ++ " : List (List SRow) := " ++ grows ++ "\n"

end FreezeTag.Chord

open FreezeTag.Chord in
def main (args : List String) : IO Unit := do
  let P9 : Params := ⟨9, 900, 0, 0, 0⟩
  match args with
  | ["point", i] =>
    IO.println ("import FreezeTag.ChordTab\n\nnamespace FreezeTag.Chord.T9\nopen FreezeTag.Lin\n\n" ++
      pointLean P9 i.toNat! ++ "\nend FreezeTag.Chord.T9")
  | ["base", tag, g1, bh, lo, hi] =>
    let P : Params := ⟨9, g1.toInt!, bh.toInt!, lo.toInt!, hi.toInt!⟩
    IO.println ("import FreezeTag.ChordTab\n\nnamespace FreezeTag.Chord.T9\nopen FreezeTag.Lin\n\n" ++
      "def base" ++ tag ++ " : List SRow := " ++ rowsLean (base P) ++ "\n\nend FreezeTag.Chord.T9")
  | ["groups", i] =>
    IO.println ("import FreezeTag.ChordTab2\n\nnamespace FreezeTag.Chord.T9\nopen FreezeTag.Lin\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\n" ++
      groupsLean P9 i.toNat! ++ "\nend FreezeTag.Chord.T9")
  | ["baserefl", tag, g1, bh, lo, hi] =>
    let P : Params := ⟨9, g1.toInt!, bh.toInt!, lo.toInt!, hi.toInt!⟩
    IO.println ("import FreezeTag.ChordTab2\n\nnamespace FreezeTag.Chord.T9\nopen FreezeTag.Lin\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\n" ++
      "def base" ++ tag ++ " : List SRow := " ++ rowsLean (base P ++ [ge (Form.var 1) (Form.var 8) false]) ++ "\n\nend FreezeTag.Chord.T9")
  | _ => throw (IO.userError "usage: point <i> | groups <i> | base <tag> ... | baserefl <tag> <g1> <bHigh> <lamLo> <lamHi>")
