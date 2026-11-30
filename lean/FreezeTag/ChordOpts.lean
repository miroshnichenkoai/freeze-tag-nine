import FreezeTag.ChordGen
import FreezeTag.LinCoreH

/-!
# The decision tree of the chord search

A path is decoded step by step. At a point boundary the hint names the next point to branch on (any point not
yet assigned); its options are the side structures of that point. Then the options are the walker indices `J`
(`[m]` if A is empty, else `1..m`), then, for each `jw` of `[0]` (A empty) or `0..J-1`, the splits `k0` from
`jw - 1` to `m - 1`. When every point is assigned, one more step adds the level-2 rows; after it nothing is left.
This is the search of `checks/chord_exact.py` with a free choice of the point order.
-/

namespace FreezeTag.Chord

open FreezeTag.Lin

variable (P : Params)

/-- The walker indices of a structure. -/
def jList (s : Struct) : List Nat := if s.A = [] then [s.m] else (List.range (s.m + 1)).filter (1 ≤ ·)

/-- The window indices `jw` for which the server must fail, given `J`. -/
def jwList (s : Struct) (J : Nat) : List Nat := if s.A = [] then [0] else List.range J

/-- The splits `k0 = jw - 1 .. m - 1`. -/
def k0List (s : Struct) (jw : Nat) : List Int :=
  (List.range (s.m + 1 - jw)).map (fun t => Int.ofNat t + Int.ofNat jw - 1)

/-- Decoding state: completed points with their chosen sides, the point in progress (point, structure, `J` once
chosen, number of `jw` steps done), whether the level-2 step is done, and whether the path is invalid. -/
structure St where
  chosen : List (Nat × (Nat × Nat × Nat))
  cur : Option (Nat × Struct × Option Nat × Nat)
  fin : Bool
  bad : Bool

def St.init : St := ⟨[], none, false, false⟩

def St.invalid (s : St) : St := { s with bad := true }

/-- One step of the path. -/
def step (st : St) (hj : Nat × Nat) : St :=
  let h := hj.1
  let j := hj.2
  if st.bad || st.fin then st.invalid
  else
    match st.cur with
    | none =>
      if st.chosen.length = P.n then (if j = 0 then { st with fin := true } else st.invalid)
      else if h < P.n ∧ !(st.chosen.any (·.1 == h)) then
        match (structures P h)[j]? with
        | some s => { st with cur := some (h, s, none, 0) }
        | none => st.invalid
      else st.invalid
    | some (i, s, none, _) =>
      match (jList s)[j]? with
      | some J => { st with cur := some (i, s, some J, 0) }
      | none => st.invalid
    | some (i, s, some J, t) =>
      if j < (k0List s ((jwList s J).getD t 0)).length then
        if t + 1 = (jwList s J).length then
          { st with chosen := st.chosen ++ [(i, (s.side, s.r, s.m))], cur := none }
        else { st with cur := some (i, s, some J, t + 1) }
      else st.invalid

def decode (path : List (Nat × Nat)) : St := path.foldl (step P) St.init

/-- The chosen sides in point order, for `combOrder`. -/
def chosenByPoint (st : St) : List (Nat × Nat × Nat) :=
  (List.range P.n).map (fun i => ((st.chosen.find? (·.1 == i)).map (·.2)).getD (0, 0, 0))

/-- The options at the node `path` with hint `h`. -/
def chordOpts (path : List (Nat × Nat)) (h : Nat) : Option (List (List Row)) :=
  let st := decode P path
  if st.bad || st.fin then none
  else
    match st.cur with
    | none =>
      if st.chosen.length = P.n then
        some [((combOrder P (chosenByPoint P st)).bind (fullOrderRows P)).getD []]
      else if h < P.n ∧ !(st.chosen.any (·.1 == h)) then some ((structures P h).map (·.rows))
      else none
    | some (i, s, none, _) =>
      let T := walkerT P i s.A s.W
      some ((jList s).map (fun J => [ge (T.getD J Form.zero) (formK P) true]))
    | some (i, s, some J, t) =>
      let ta := walkerTA P i s.A
      let jw := (jwList s J).getD t 0
      some ((k0List s jw).map (fun k0 => serverLate P i s.A s.W ta jw k0))

end FreezeTag.Chord
