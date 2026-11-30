import FreezeTag.LinCore

namespace FreezeTag.Lin

/-! ## Search trees whose options depend on the path

A node is named by its path: the list of (hint, chosen option) pairs from the root. At a node the token
`branch h` chooses a hint `h` (for example the point to branch on), and `opts path h` gives the options there
(`none`: no branching allowed). -/

/-- Tokens with hints. -/
inductive HTok where
  | cert : List (Nat × Nat) → HTok
  | branch : Nat → HTok
deriving DecidableEq, Repr

/-- Check the children of a node, one per option, threading the stream; `f j o` checks the child of option `j`. -/
def runOptsH (f : Nat → List Row → List HTok → Option (List HTok)) :
    Nat → List (List Row) → List HTok → Option (List HTok)
  | _, [], toks => some toks
  | j, o :: os, toks =>
    match f j o toks with
    | some rest => runOptsH f (j + 1) os rest
    | none => none

/-- Check the subtree at `path` with constraints `cons` (`fuel` bounds the depth). -/
def runH (opts : List (Nat × Nat) → Nat → Option (List (List Row))) (ub : List Int) :
    Nat → List (Nat × Nat) → List Row → List HTok → Option (List HTok)
  | _, _, cons, HTok.cert c :: rest => if checkCert cons ub c then some rest else none
  | 0, _, _, HTok.branch _ :: _ => none
  | f + 1, path, cons, HTok.branch h :: rest =>
    match opts path h with
    | none => none
    | some os => runOptsH (fun j o toks => runH opts ub f (path ++ [(h, j)]) (cons ++ o) toks) 0 os rest
  | _, _, _, [] => none

/-- The constraints at a node: the base system and the chosen option at every step of the path. -/
def nodeConsH (opts : List (Nat × Nat) → Nat → Option (List (List Row))) (base : List Row) :
    List (Nat × Nat) → List Row
  | path => base ++ ((List.range path.length).flatMap (fun t =>
      let pre := path.take t
      let hj := path.getD t (0, 0)
      ((opts pre hj.1).getD []).getD hj.2 []))

/-- Each entry `(path, toks)` is accepted by `runH` at its node. -/
def entriesOkH (opts : List (Nat × Nat) → Nat → Option (List (List Row))) (ub : List Int) (fuel : Nat)
    (base : List Row) (entries : List (List (Nat × Nat) × List HTok)) : Bool :=
  entries.all (fun e => runH opts ub fuel e.1 (nodeConsH opts base e.1) e.2 == some [])

/-- Every branch below `path` passes through an entry: at a node that is not an entry, the hint `hint path` must
give options, and every option's child must be covered. -/
def coversH (opts : List (Nat × Nat) → Nat → Option (List (List Row))) (paths : List (List (Nat × Nat)))
    (hint : List (Nat × Nat) → Nat) : Nat → List (Nat × Nat) → Bool
  | fuel, path =>
    paths.contains path ||
      match fuel with
      | 0 => false
      | f + 1 =>
        match opts path (hint path) with
        | none => false
        | some os => (List.range os.length).all (fun j => coversH opts paths hint f (path ++ [(hint path, j)]))

theorem entriesOkH_append (opts : List (Nat × Nat) → Nat → Option (List (List Row))) (ub : List Int)
    (fuel : Nat) (base : List Row) (a b : List (List (Nat × Nat) × List HTok)) :
    entriesOkH opts ub fuel base (a ++ b) = (entriesOkH opts ub fuel base a && entriesOkH opts ub fuel base b) := by
  simp [entriesOkH, List.all_append]


end FreezeTag.Lin
