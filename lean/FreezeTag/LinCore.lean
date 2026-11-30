/-!
# Computable part of the certificate checker (no Mathlib, so that data files load fast)

See `FreezeTag/LinCheck.lean` for the meaning of these definitions and their soundness theorems.
-/

namespace FreezeTag.Lin

/-- A linear constraint with integer data. -/
structure Row where
  coef : List Int
  const : Int
  strict : Bool
deriving DecidableEq, Repr

/-- `a + m * b`, entrywise, padding the shorter list with zeros. -/
def addScaled (m : Int) : List Int → List Int → List Int
  | a :: as, b :: bs => (a + m * b) :: addScaled m as bs
  | as, [] => as
  | [], b :: bs => (m * b) :: addScaled m [] bs

/-- The combination of the certificate's rows: coefficients, constant, and whether a strict row has a positive
multiplier. `none` if an index is out of range. -/
def combine (rows : List Row) : List (Nat × Nat) → Option (List Int × Int × Bool)
  | [] => some ([], 0, false)
  | (i, m) :: rest =>
    match rows[i]?, combine rows rest with
    | some r, some (c, k, s) => some (addScaled m c r.coef, k + m * r.const, s || (r.strict && decide (0 < m)))
    | _, _ => none

/-- `Σ_k max(c_k, 0) * ub_k`; `none` if `c` is longer than `ub`. -/
def boxMax : List Int → List Int → Option Int
  | [], _ => some 0
  | _ :: _, [] => none
  | c :: cs, u :: us => (boxMax cs us).map (fun t => max c 0 * u + t)

/-- The certificate check. -/
def checkCert (rows : List Row) (ub : List Int) (cert : List (Nat × Nat)) : Bool :=
  match combine rows cert with
  | some (c, k, true) =>
    match boxMax c ub with
    | some t => decide (k + t ≤ 0)
    | none => false
  | _ => false

/-- Tokens of a search tree in preorder. -/
inductive Tok where
  | cert : List (Nat × Nat) → Tok
  | split : Tok
deriving DecidableEq, Repr

/-- Check the subtrees of the systems `os`, each under `cons ++ o`, threading the stream. -/
def runOpts (f : List Row → List Tok → Option (List Tok)) (cons : List Row) :
    List (List Row) → List Tok → Option (List Tok)
  | [], toks => some toks
  | o :: os, toks =>
    match f (cons ++ o) toks with
    | some rest => runOpts f cons os rest
    | none => none

/-- Check the subtree at level `i` with constraints `cons`; `k` levels remain. Returns the rest of the stream. -/
def run (opts : Nat → List (List Row)) (ub : List Int) : Nat → Nat → List Row → List Tok → Option (List Tok)
  | _, _, cons, Tok.cert c :: rest => if checkCert cons ub c then some rest else none
  | 0, _, _, Tok.split :: _ => none
  | k + 1, i, cons, Tok.split :: rest => runOpts (run opts ub k (i + 1)) cons (opts i) rest
  | _, _, _, [] => none

/-- The constraints at the node named by `path`: the base system and the chosen system of each level. -/
def nodeCons (opts : Nat → List (List Row)) (base : List Row) (path : List Nat) : List Row :=
  base ++ (path.zipIdx.flatMap (fun p => (opts p.2).getD p.1 []))

/-- Every branch below `path` passes through a node of `paths` (`fuel` bounds the depth). -/
def covers (opts : Nat → List (List Row)) (paths : List (List Nat)) (n : Nat) : Nat → List Nat → Bool
  | fuel, path =>
    paths.contains path ||
      match fuel with
      | 0 => false
      | f + 1 => decide (path.length < n) &&
          (List.range (opts path.length).length).all (fun j => covers opts paths n f (path ++ [j]))

/-- Each entry is accepted by `run` at its node. -/
def entriesOk (opts : Nat → List (List Row)) (ub : List Int) (n : Nat) (base : List Row)
    (entries : List (List Nat × List Tok)) : Bool :=
  entries.all (fun e => run opts ub (n - e.1.length) e.1.length (nodeCons opts base e.1) e.2 == some [])

theorem entriesOk_append (opts : Nat → List (List Row)) (ub : List Int) (n : Nat) (base : List Row)
    (a b : List (List Nat × List Tok)) :
    entriesOk opts ub n base (a ++ b) = (entriesOk opts ub n base a && entriesOk opts ub n base b) := by
  simp [entriesOk, List.all_append]

end FreezeTag.Lin
