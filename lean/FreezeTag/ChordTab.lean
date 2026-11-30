import FreezeTag.ChordOpts
import FreezeTag.LinSparse

/-!
# The chord search with precomputed tables

The kernel cannot afford to rebuild the generator's rows at every node (the base rows alone take about 30 s), so
the rows are stored as literal tables of sparse rows, indexed like the generator:

- `Tables.base`: the base rows of one bin;
- `Tables.info i s = (side, r, m)` and `Tables.srows i s`: structure `s` of point `i`;
- `Tables.jrows i s t`: the walker row for the `t`-th `J` of `jList`;
- `Tables.srv i s jw t`: the server rows for `jw` and the `t`-th `k0` of `k0List`.

`chordOptsT` is `chordOpts` read from tables (`ChordTabEq` proves the tables equal the generator's rows, mapped
by `toSparse`). The level-2 rows, needed only at the leaves, are still generated.
-/

namespace FreezeTag.Chord

open FreezeTag.Lin

structure Tables where
  base : List SRow
  info : List (List (Nat × Nat × Nat))
  srows : List (List (List SRow))
  jrows : List (List (List (List SRow)))
  srv : List (List (List (List (List SRow))))

def Tables.metaAt (T : Tables) (i s : Nat) : Option (Nat × Nat × Nat) := (T.info.getD i [])[s]?

/-- The walker indices and window indices from `(side, r, m)`, as `jList` and `jwList`. -/
def jListM (rm : Nat × Nat) : List Nat := if rm.1 = 0 then [rm.2] else (List.range (rm.2 + 1)).filter (1 ≤ ·)
def jwListM (rm : Nat × Nat) (J : Nat) : List Nat := if rm.1 = 0 then [0] else List.range J
def k0Count (m jw : Nat) : Nat := m + 1 - jw

/-- Decoding state with table indices: completed points with their sides, the point in progress (point,
structure index, `J` index once chosen, number of `jw` steps done), finished, invalid. -/
structure StT where
  chosen : List (Nat × (Nat × Nat × Nat))
  cur : Option (Nat × Nat × Option Nat × Nat)
  fin : Bool
  bad : Bool

def StT.init : StT := ⟨[], none, false, false⟩

def stepT (P : Params) (T : Tables) (st : StT) (hj : Nat × Nat) : StT :=
  let h := hj.1
  let j := hj.2
  if st.bad || st.fin then { st with bad := true }
  else
    match st.cur with
    | none =>
      if st.chosen.length = P.n then (if j = 0 then { st with fin := true } else { st with bad := true })
      else if h < P.n ∧ !(st.chosen.any (·.1 == h)) then
        match T.metaAt h j with
        | some _ => { st with cur := some (h, j, none, 0) }
        | none => { st with bad := true }
      else { st with bad := true }
    | some (i, s, none, _) =>
      match T.metaAt i s with
      | some (_, r, m) => if j < (jListM (r, m)).length then { st with cur := some (i, s, some j, 0) }
        else { st with bad := true }
      | none => { st with bad := true }
    | some (i, s, some tJ, t) =>
      match T.metaAt i s with
      | some (side, r, m) =>
        let J := (jListM (r, m)).getD tJ 0
        let jws := jwListM (r, m) J
        if j < k0Count m (jws.getD t 0) then
          if t + 1 = jws.length then { st with chosen := st.chosen ++ [(i, (side, r, m))], cur := none }
          else { st with cur := some (i, s, some tJ, t + 1) }
        else { st with bad := true }
      | none => { st with bad := true }

def decodeT (P : Params) (T : Tables) (path : List (Nat × Nat)) : StT := path.foldl (stepT P T) StT.init

def chosenByPointT (P : Params) (st : StT) : List (Nat × Nat × Nat) :=
  (List.range P.n).map (fun i => ((st.chosen.find? (·.1 == i)).map (·.2)).getD (0, 0, 0))

/-- The options at a node, read from the tables. -/
def chordOptsT (P : Params) (T : Tables) (path : List (Nat × Nat)) (h : Nat) : Option (List (List SRow)) :=
  let st := decodeT P T path
  if st.bad || st.fin then none
  else
    match st.cur with
    | none =>
      if st.chosen.length = P.n then
        some [(((combOrder P (chosenByPointT P st)).bind (fullOrderRows P)).getD []).map toSparse]
      else if h < P.n ∧ !(st.chosen.any (·.1 == h)) then some (T.srows.getD h [])
      else none
    | some (i, s, none, _) => some ((T.jrows.getD i []).getD s [])
    | some (i, s, some tJ, t) =>
      match T.metaAt i s with
      | some (_, r, m) =>
        let J := (jListM (r, m)).getD tJ 0
        let jw := (jwListM (r, m) J).getD t 0
        some ((((T.srv.getD i []).getD s []).getD jw []).take (k0Count m jw))
      | none => none

end FreezeTag.Chord
