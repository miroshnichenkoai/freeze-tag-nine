import FreezeTag.ChordTab2

/-!
# The tables as functions of the generator

`genInfo`, `genSrows`, `genJrows`, `genSrv`, `genGroups`, `genGrows` compute, for one point, exactly what the
table files store (`ChordTabDump.lean` prints them). `ChordTabEq` proves the stored tables equal these.
-/

namespace FreezeTag.Chord

open FreezeTag.Lin

def bOfS (P : Params) (s : Struct) : Nat := if s.side = 0 then s.r + s.m else P.n - 1 - (s.r + s.m)

def genInfo (P : Params) (i : Nat) : List (Nat × Nat × Nat) := (structures P i).map (fun s => (s.side, s.r, s.m))

def genSrows (P : Params) (i : Nat) : List (List SRow) := (structures P i).map (fun s => s.rows.map toSparse)

def genJrows (P : Params) (i : Nat) : List (List (List SRow)) := (structures P i).map (fun s =>
  let T := walkerT P i s.A s.W
  (jList s).map (fun J => [toSparse (ge (T.getD J Form.zero) (formK P) true)]))

def genSrv (P : Params) (i : Nat) : List (List (List (List SRow))) := (structures P i).map (fun s =>
  let ta := walkerTA P i s.A
  (List.range s.m).map (fun jw => (k0List s jw).map (fun k0 => (serverLate P i s.A s.W ta jw k0).map toSparse)))

def genGroups (P : Params) (i : Nat) : List (List Nat) :=
  let ss := structures P i
  (List.range P.n).map (fun b => (List.range ss.length).filter (fun t =>
    bOfS P (ss.getD t ⟨0, 0, 0, [], [], []⟩) == b))

def genGrows (P : Params) (i : Nat) : List (List SRow) :=
  let ss := structures P i
  let rowsOf := fun t => (ss.getD t ⟨0, 0, 0, [], [], []⟩).rows.map toSparse
  (genGroups P i).map (fun g =>
    match g with
    | [] => []
    | t0 :: rest => (rowsOf t0).filter (fun r => rest.all (fun t => (rowsOf t).contains r)))

end FreezeTag.Chord
