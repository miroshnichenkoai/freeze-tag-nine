import FreezeTag.LinCore

/-!
# The linear systems of the arc search (Propositions 6 and 7, and the small cases)

Variables: `x k = g_k` (the arc gap from point `k` to point `k + 1`, `k < n`) and `x n = β`; `L = Σ g / 2`,
`Λ = L - β`. A linear form is stored multiplied by `D = 10000`, so that every constant used is an integer. The
systems mirror `checks/arc_exact.py` (rule `w3a`): `base` and, for each point `i`, `badSides i`, the systems of
which one holds when a side of `i` is served neither in the sense of Lemma W2a nor of Lemma W3a.
-/

namespace FreezeTag.Arc

open FreezeTag.Lin

/-- Parameters, all multiplied by `D`: lower bound on `g1`, upper bound on `β`, bounds on `Λ`. -/
structure Params where
  n : Nat
  g1Low : Int
  betaHigh : Int
  lamLow : Int
  lamHigh : Int
deriving Repr

def D : Int := 10000

/-- A linear form `Σ coef_k x_k + const`, multiplied by `D`. -/
structure Form where
  coef : List Int
  const : Int

def Form.add (a b : Form) : Form := ⟨addScaled 1 a.coef b.coef, a.const + b.const⟩
def Form.sub (a b : Form) : Form := ⟨addScaled (-1) a.coef b.coef, a.const - b.const⟩
def Form.cnst (c : Int) : Form := ⟨[], c⟩

/-- `D * x_k`. -/
def Form.var (k : Nat) : Form := ⟨List.replicate k 0 ++ [D], 0⟩

/-- `D * Σ_{k ∈ ks} x_k` (with multiplicity). -/
def Form.sumVars (ks : List Nat) : Form := ks.foldr (fun k f => (Form.var k).add f) (Form.cnst 0)

variable (P : Params)

def formL : Form := ⟨List.replicate P.n (D / 2), 0⟩
def formBeta : Form := Form.var P.n
def formLam : Form := (formL P).sub (formBeta P)
def formLamM2 : Form := (formLam P).sub (Form.cnst (2 * D))
def formG1 : Form := (formLamM2 P).sub (formBeta P)

/-- Counterclockwise arc from point `i` to the `o`-th point after it. -/
def ccw (i o : Nat) : Form := Form.sumVars ((List.range o).map (fun l => (i + l) % P.n))

/-- Clockwise arc from point `i` to the `o`-th point before it. -/
def cw (i o : Nat) : Form := Form.sumVars ((List.range o).map (fun l => (i + P.n - (l + 1) % P.n) % P.n))

/-- `a ≥ b`, or `a > b` if `strict`. -/
def ge (a b : Form) (strict : Bool) : Row := ⟨(a.sub b).coef, (a.sub b).const, strict⟩

def base : List Row :=
  ((List.range P.n).map (fun k => ge (Form.var k) (Form.cnst 0) true)) ++
  [ge (formL P) (Form.cnst (3 * D)) false, ge (Form.cnst (4 * D)) (formL P) false,
   ge (formBeta P) (Form.cnst 0) false, ge (Form.cnst P.betaHigh) (formBeta P) false,
   ge (formLam P) (Form.cnst P.lamLow) false, ge (Form.cnst P.lamHigh) (formLam P) false,
   ge (formG1 P) (Form.cnst P.g1Low) false] ++
  ((List.range (P.n - 1)).map (fun k => ge (Form.var 0) (Form.var (k + 1)) false))

/-- The side `side` (0: counterclockwise, 1: clockwise) of point `i`, window points `a..b`: the four (or three)
membership constraints. -/
def windowCons (side i a b : Nat) : List Row :=
  let dist := if side = 0 then ccw P i else cw P i
  [ge (formLam P) (dist (a - 1)) false, ge (dist a) (formLam P) true] ++
  (if side = 0 then
    [ge (formL P) (dist b) false] ++ (if b ≤ P.n - 2 then [ge (dist (b + 1)) (formL P) true] else [])
  else
    [ge (formL P) (dist b) true] ++ (if b ≤ P.n - 2 then [ge (dist (b + 1)) (formL P) false] else []))

/-- The gap `d` next to point `i` on side `side`. -/
def sideGap (side i : Nat) : Form :=
  if side = 0 then Form.var i else Form.var ((i + P.n - 1) % P.n)

/-- The split systems for `w(points lo..b) > Λ - 2 - d`, one per split `k0 ∈ lo - 1 .. b`. -/
def splitCons (side i lo b : Nat) : List (List Row) :=
  let dist := if side = 0 then ccw P i else cw P i
  let c := (formLamM2 P).sub (sideGap P side i)
  (List.range (b + 2 - lo)).map (fun t =>
    let k0 := lo - 1 + t
    (if lo ≤ k0 then [ge ((dist b).sub (dist k0)) c true] else []) ++
    (if k0 + 1 ≤ b then [ge ((dist (k0 + 1)).sub (dist lo)) c true] else []))

/-- The window positions `(a, b)` with `2 ≤ a < b ≤ n - 1`, in the order of `arc_exact.py`. -/
def windows : List (Nat × Nat) :=
  (List.range P.n).flatMap (fun a =>
    (List.range P.n).filterMap (fun b => if 2 ≤ a ∧ a < b ∧ b ≤ P.n - 1 then some (a, b) else none))

/-- Rule w3a: the bad-side systems of point `i`. -/
def badSides (i : Nat) : List (List Row) :=
  [0, 1].flatMap (fun side =>
    (windows P).flatMap (fun ab =>
      let a := ab.1
      let b := ab.2
      if a = 2 ∧ b = 3 then []
      else
        let lo := if a = 2 then a + 1 else a
        (splitCons P side i lo b).map (fun extra => windowCons P side i a b ++ extra)))

/-- The box: `0 ≤ g_k ≤ 8` (since `2L ≤ 8`) and `0 ≤ β ≤ 4`. -/
def ub : List Int := List.replicate P.n 8 ++ [4]

end FreezeTag.Arc
