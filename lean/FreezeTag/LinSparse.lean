import FreezeTag.LinCoreH

/-!
# Sparse rows (computable, no Mathlib)

`SRow`: a constraint `Σ c x_k + const ≥ 0` (`> 0` if strict) with the nonzero coefficients as pairs `(k, c)`.
`toSparse` converts a dense `Row`; `checkCertS` and `runHS` are `checkCert` and `runH` for sparse rows, with the
combination accumulated in a dense list of length `dim`.
-/

namespace FreezeTag.Lin

structure SRow where
  coef : List (Nat × Int)
  const : Int
  strict : Bool
deriving DecidableEq, Repr

/-- The nonzero coefficients of a dense row, as pairs. -/
def toSparse (r : Row) : SRow :=
  ⟨(r.coef.zipIdx.filter (fun p => p.1 != 0)).map (fun p => (p.2, p.1)), r.const, r.strict⟩

/-- `acc + m * c` at position `k` of a dense list (padding with zeros). -/
def addAt (m : Int) : List Int → Nat → Int → List Int
  | a :: as, 0, c => (a + m * c) :: as
  | [], 0, c => [m * c]
  | a :: as, k + 1, c => a :: addAt m as k c
  | [], k + 1, c => 0 :: addAt m [] k c

def addSparse (m : Int) (acc : List Int) (cs : List (Nat × Int)) : List Int :=
  cs.foldl (fun a kc => addAt m a kc.1 kc.2) acc

def combineS (rows : List SRow) : List (Nat × Nat) → Option (List Int × Int × Bool)
  | [] => some ([], 0, false)
  | (i, m) :: rest =>
    match rows[i]?, combineS rows rest with
    | some r, some (c, k, s) => some (addSparse m c r.coef, k + m * r.const, s || (r.strict && decide (0 < m)))
    | _, _ => none

def checkCertS (rows : List SRow) (ub : List Int) (cert : List (Nat × Nat)) : Bool :=
  match combineS rows cert with
  | some (c, k, true) =>
    match boxMax c ub with
    | some t => decide (k + t ≤ 0)
    | none => false
  | _ => false

def runOptsHS (f : Nat → List SRow → List HTok → Option (List HTok)) :
    Nat → List (List SRow) → List HTok → Option (List HTok)
  | _, [], toks => some toks
  | j, o :: os, toks =>
    match f j o toks with
    | some rest => runOptsHS f (j + 1) os rest
    | none => none

def runHS (opts : List (Nat × Nat) → Nat → Option (List (List SRow))) (ub : List Int) :
    Nat → List (Nat × Nat) → List SRow → List HTok → Option (List HTok)
  | _, _, cons, HTok.cert c :: rest => if checkCertS cons ub c then some rest else none
  | 0, _, _, HTok.branch _ :: _ => none
  | f + 1, path, cons, HTok.branch h :: rest =>
    match opts path h with
    | none => none
    | some os => runOptsHS (fun j o toks => runHS opts ub f (path ++ [(h, j)]) (cons ++ o) toks) 0 os rest
  | _, _, _, [] => none

def nodeConsHS (opts : List (Nat × Nat) → Nat → Option (List (List SRow))) (base : List SRow) :
    List (Nat × Nat) → List SRow
  | path => base ++ ((List.range path.length).flatMap (fun t =>
      let pre := path.take t
      let hj := path.getD t (0, 0)
      ((opts pre hj.1).getD []).getD hj.2 []))

def entriesOkHS (opts : List (Nat × Nat) → Nat → Option (List (List SRow))) (ub : List Int) (fuel : Nat)
    (base : List SRow) (entries : List (List (Nat × Nat) × List HTok)) : Bool :=
  entries.all (fun e => runHS opts ub fuel e.1 (nodeConsHS opts base e.1) e.2 == some [])

def coversHS (opts : List (Nat × Nat) → Nat → Option (List (List SRow))) (paths : List (List (Nat × Nat)))
    (hint : List (Nat × Nat) → Nat) : Nat → List (Nat × Nat) → Bool
  | fuel, path =>
    paths.contains path ||
      match fuel with
      | 0 => false
      | f + 1 =>
        match opts path (hint path) with
        | none => false
        | some os => (List.range os.length).all (fun j => coversHS opts paths hint f (path ++ [(hint path, j)]))

theorem entriesOkHS_append (opts : List (Nat × Nat) → Nat → Option (List (List SRow))) (ub : List Int)
    (fuel : Nat) (base : List SRow) (a b : List (List (Nat × Nat) × List HTok)) :
    entriesOkHS opts ub fuel base (a ++ b) = (entriesOkHS opts ub fuel base a && entriesOkHS opts ub fuel base b) := by
  simp [entriesOkHS, List.all_append]

end FreezeTag.Lin
