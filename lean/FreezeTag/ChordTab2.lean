import FreezeTag.ChordTab

/-!
# The chord search with a free order of case splits (the tree of `scratchpad/n9tree/chord_tree.py`)

Per point `i` there are four kinds of variables, chosen at each node by the hint `16 i + code`:

- code 0, `b_i`: the number of points at counterclockwise offset below `L` from `p_i` (`0..8`); option rows: the
  rows common to all structures with this `b` (`grows`, the intersection in the order of the first structure);
- code 1, the structure of `p_i`, among those with the chosen `b` (`groups`, increasing structure index);
- code 2, `J`, once the structure is chosen (as `jListM`);
- code `3 + p`, the split `k0` of the `p`-th `jw`, once `J` is chosen.

When every point has a structure, a `J` and all its splits, one more step adds the level-2 rows. The tables
`grows`, `groups` extend `Tables`; `b` of a structure is `r + m` (side 0) or `n - 1 - (r + m)` (side 1).
-/

namespace FreezeTag.Chord

open FreezeTag.Lin

structure Tables2 extends Tables where
  groups : List (List (List Nat))
  grows : List (List (List SRow))

/-- The state of one point: `b`, structure index, `J` index, and the chosen splits (one per `jw`). -/
structure PSt where
  b : Option Nat
  s : Option Nat
  tJ : Option Nat
  ks : List (Option Nat)

def PSt.empty : PSt := ⟨none, none, none, []⟩

def PSt.complete (p : PSt) : Bool := p.s.isSome && p.tJ.isSome && p.ks.all Option.isSome

structure StT2 where
  pts : List PSt
  fin : Bool
  bad : Bool

def StT2.init (n : Nat) : StT2 := ⟨List.replicate n PSt.empty, false, false⟩

def StT2.allComplete (st : StT2) : Bool := st.pts.all PSt.complete

def setAt (l : List PSt) (i : Nat) (p : PSt) : List PSt := l.set i p

def stepT2 (P : Params) (T : Tables2) (st : StT2) (hj : Nat × Nat) : StT2 :=
  let bad := { st with bad := true }
  if st.bad || st.fin then bad
  else if st.allComplete then (if hj.2 = 0 then { st with fin := true } else bad)
  else
    let i := hj.1 / 16
    let code := hj.1 % 16
    let j := hj.2
    if i < P.n then
      let p := st.pts.getD i PSt.empty
      if code = 0 then
        if p.b.isNone && p.s.isNone && j < P.n then { st with pts := setAt st.pts i { p with b := some j } } else bad
      else if code = 1 then
        match p.b, p.s with
        | some bv, none =>
          match ((T.groups.getD i []).getD bv [])[j]? with
          | some sv => { st with pts := setAt st.pts i { p with s := some sv } }
          | none => bad
        | _, _ => bad
      else if code = 2 then
        match p.s, p.tJ, T.toTables.metaAt i (p.s.getD 0) with
        | some _, none, some (_, r, m) =>
          if j < (jListM (r, m)).length then
            let J := (jListM (r, m)).getD j 0
            { st with pts := setAt st.pts i { p with tJ := some j, ks := List.replicate (jwListM (r, m) J).length none } }
          else bad
        | _, _, _ => bad
      else
        let q := code - 3
        match p.s, p.tJ, T.toTables.metaAt i (p.s.getD 0) with
        | some _, some tJ, some (_, r, m) =>
          let J := (jListM (r, m)).getD tJ 0
          let jw := (jwListM (r, m) J).getD q 0
          if q < p.ks.length && (p.ks.getD q none).isNone && j < k0Count m jw then
            { st with pts := setAt st.pts i { p with ks := p.ks.set q (some j) } }
          else bad
        | _, _, _ => bad
    else bad

def decodeT2 (P : Params) (T : Tables2) (path : List (Nat × Nat)) : StT2 := path.foldl (stepT2 P T) (StT2.init P.n)

/-- The chosen sides `(side, r, m)` in point order, for `combOrder`. -/
def chosenT2 (P : Params) (T : Tables2) (st : StT2) : List (Nat × Nat × Nat) :=
  (List.range P.n).map (fun i => (T.toTables.metaAt i ((st.pts.getD i PSt.empty).s.getD 0)).getD (0, 0, 0))

/-- The options at a node for the hint `h`. -/
def chordOptsT2 (P : Params) (T : Tables2) (path : List (Nat × Nat)) (h : Nat) : Option (List (List SRow)) :=
  let st := decodeT2 P T path
  if st.bad || st.fin then none
  else if st.allComplete then
    some [(((combOrder P (chosenT2 P T st)).bind (fullOrderRows P)).getD []).map toSparse]
  else
    let i := h / 16
    let code := h % 16
    if i < P.n then
      let p := st.pts.getD i PSt.empty
      if code = 0 then
        if p.b.isNone && p.s.isNone then some (T.grows.getD i []) else none
      else if code = 1 then
        match p.b, p.s with
        | some bv, none => some (((T.groups.getD i []).getD bv []).map (fun sv => (T.srows.getD i []).getD sv []))
        | _, _ => none
      else if code = 2 then
        match p.s, p.tJ with
        | some sv, none => some ((T.jrows.getD i []).getD sv [])
        | _, _ => none
      else
        let q := code - 3
        match p.s, p.tJ, T.toTables.metaAt i (p.s.getD 0) with
        | some sv, some tJ, some (_, r, m) =>
          let J := (jListM (r, m)).getD tJ 0
          let jw := (jwListM (r, m) J).getD q 0
          if q < p.ks.length && (p.ks.getD q none).isNone then
            some ((((T.srv.getD i []).getD sv []).getD jw []).take (k0Count m jw))
          else none
        | _, _, _ => none
    else none

end FreezeTag.Chord
