import FreezeTag.LinCore

/-!
# The linear systems of the chord search for nine points (Proposition 9)

A mirror of `checks/chord_exact.py`, row for row and in the same order. Variables: `x k = g_k` (`k < N`), `x N = β`,
and for `i < j` the chords `c_ij = η(p_j - p_i)` at `cIdx i j` and `e_ij = η(p_i + p_j)` at `cIdx i j + 1`. The
2N points are `p_0 .. p_{N-1}` (indices `< N`) and their antipodes (index `N + i` is `-p_i`). Forms are stored
multiplied by `D = 10000`; constants are given as numerators over `D`.
-/

namespace FreezeTag.Chord

open FreezeTag.Lin

/-- Parameters: number of points, lower bound on `g1`, upper bound on `β`, bin of `Λ` (numerators over `D`). -/
structure Params where
  n : Nat
  g1Low : Int
  bHigh : Int
  lamLo : Int
  lamHi : Int
deriving Repr

def D : Int := 10000

structure Form where
  coef : List Int
  const : Int

def Form.add (a b : Form) : Form := ⟨addScaled 1 a.coef b.coef, a.const + b.const⟩
def Form.sub (a b : Form) : Form := ⟨addScaled (-1) a.coef b.coef, a.const - b.const⟩
def Form.smul (s : Int) (a : Form) : Form := ⟨addScaled s [] a.coef, s * a.const⟩
def Form.cnst (c : Int) : Form := ⟨[], c⟩
def Form.zero : Form := ⟨[], 0⟩
def Form.var (k : Nat) : Form := ⟨List.replicate k 0 ++ [D], 0⟩
/-- Some variable has a nonzero coefficient (the filter `if add(...)[0]` of the Python code). -/
def Form.nontrivial (a : Form) : Bool := a.coef.any (· != 0)

/-- `a ≥ b`, or `a > b` if `strict`. -/
def ge (a b : Form) (strict : Bool) : Row := ⟨(a.sub b).coef, (a.sub b).const, strict⟩

variable (P : Params)

/-- Index of the pair `i < j` in the lexicographic order. -/
def pairIndex (i j : Nat) : Nat := ((List.range i).map (fun i' => P.n - 1 - i')).sum + (j - i - 1)

def cIdx (i j : Nat) : Nat := P.n + 1 + 2 * pairIndex P i j

/-- The distance between two of the 2N points. -/
def dist (a b : Nat) : Form :=
  if a = b then Form.zero
  else
    let ia := a % P.n
    let ib := b % P.n
    let na := decide (P.n ≤ a)
    let nb := decide (P.n ≤ b)
    if na = nb then Form.var (cIdx P (min ia ib) (max ia ib))
    else if ia = ib then Form.cnst (2 * D)
    else Form.var (cIdx P (min ia ib) (max ia ib) + 1)

def formL : Form := ⟨List.replicate P.n (D / 2), 0⟩
def formB : Form := Form.var P.n
def formLam : Form := (formL P).sub (formB P)
def formK : Form := (Form.cnst D).add (formLam P)

/-- The counterclockwise arc from point `i` to the `k`-th point after it. -/
def ccw (i k : Nat) : Form :=
  (List.range k).foldr (fun q f => (Form.var ((i + q) % P.n)).add f) Form.zero

def nVars : Nat := P.n + 1 + P.n * (P.n - 1)

def ub : List Int := List.replicate P.n 8 ++ [4] ++ List.replicate (P.n * (P.n - 1)) 2

/-- All triples `a < b < c` below `m`, lexicographically. -/
def triples (m : Nat) : List (Nat × Nat × Nat) :=
  (List.range m).flatMap (fun a => (List.range m).flatMap (fun b => (List.range m).filterMap (fun c =>
    if a < b ∧ b < c then some (a, b, c) else none)))

/-- All quadruples `a < b < c < d` below `m`, lexicographically. -/
def quads (m : Nat) : List (Nat × Nat × Nat × Nat) :=
  (List.range m).flatMap (fun a => (List.range m).flatMap (fun b => (List.range m).flatMap (fun c =>
    (List.range m).filterMap (fun d => if a < b ∧ b < c ∧ c < d then some (a, b, c, d) else none))))

/-- All pairs `i < j` below `m`, lexicographically. -/
def pairs (m : Nat) : List (Nat × Nat) :=
  (List.range m).flatMap (fun i => (List.range m).filterMap (fun j => if i < j then some (i, j) else none))

def triangleRows (x y z : Nat) : List Row :=
  let lhs := (dist P x z).add (dist P z y)
  let rhs := dist P x y
  if (lhs.sub rhs).nontrivial then [ge lhs rhs false] else []

def quadRows (o : List Nat) (a b c d : Nat) : List Row :=
  let pa := o.getD a 0
  let pb := o.getD b 0
  let pc := o.getD c 0
  let pd := o.getD d 0
  let diag := (dist P pa pc).add (dist P pb pd)
  [ge diag ((dist P pa pb).add (dist P pc pd)) false, ge diag ((dist P pa pd).add (dist P pb pc)) false]

def base : List Row :=
  let n := P.n
  ((List.range n).map (fun k => ge (Form.var k) Form.zero true)) ++
  [ge (formL P) (Form.cnst (3 * D)) false, ge (Form.cnst (4 * D)) (formL P) false,
   ge (formB P) Form.zero false, ge (Form.cnst P.bHigh) (formB P) false,
   ge (formLam P) (Form.cnst P.lamLo) false, ge (Form.cnst P.lamHi) (formLam P) false,
   ge (((formLam P).sub (formB P)).sub (Form.cnst (2 * D))) (Form.cnst P.g1Low) false] ++
  ((List.range (n - 1)).map (fun k => ge (Form.var 0) (Form.var (k + 1)) false)) ++
  ((pairs n).flatMap (fun ij =>
    let i := ij.1
    let j := ij.2
    let arc := ccw P i (j - i)
    [ge arc (dist P i j) false, ge (((formL P).add (formL P)).sub arc) (dist P i j) false,
     ge (formLam P) ((dist P i j).add (dist P i (n + j))) false])) ++
  ((triples (2 * n)).flatMap (fun t =>
    let a := t.1
    let b := t.2.1
    let c := t.2.2
    triangleRows P a b c ++ triangleRows P a c b ++ triangleRows P b c a)) ++
  ((quads n).flatMap (fun q => quadRows P (List.range n) q.1 q.2.1 q.2.2.1 q.2.2.2))

/-- Mon and flat-midpoint rows for the points of `chain`, in order on a half from `u`. -/
def chainRows (u : Nat) (chain : List Nat) : List Row :=
  let n := P.n
  let mon := (chain.zip chain.tail).flatMap (fun vw =>
    let f := (dist P u vw.2).sub (dist P u vw.1)
    if f.nontrivial then [ge (dist P u vw.2) (dist P u vw.1) false] else [])
  let len := chain.length
  let fm := (pairs len).flatMap (fun ab =>
    let q := chain.getD ab.1 0
    let r := chain.getD ab.2 0
    let lhs := ((dist P u q).add (dist P q r)).add (Form.smul 2 (dist P u ((r + n) % (2 * n))))
    let rhs := (Form.cnst (4 * D)).add (dist P u r)
    if (lhs.sub rhs).nontrivial then [ge rhs lhs false] else [])
  mon ++ fm

/-- A side structure of point `i`: side (0 ccw, 1 cw), `r = |A|`, `m = |C|`, the points of A and of the window,
and its rows (offset bounds, e-arc bounds, chains). -/
structure Struct where
  side : Nat
  r : Nat
  m : Nat
  A : List Nat
  W : List Nat
  rows : List Row

def structures (i : Nat) : List Struct :=
  let n := P.n
  [0, 1].flatMap (fun side =>
    (List.range (n - 2)).flatMap (fun r =>
      ((List.range n).filter (fun m => 2 ≤ m ∧ m < n - r)).map (fun m =>
        let pts := (List.range (n - 1)).map (fun k =>
          if side = 0 then (i + (k + 1)) % n else (i + n - (k + 1)) % n)
        let o := (List.range (n - 1)).map (fun k =>
          if side = 0 then ccw P i (k + 1)
          else (((formL P).add (formL P)).sub (ccw P i (n - (k + 1)))))
        let oAt := fun t => o.getD t Form.zero
        let offs : List Row :=
          (if 1 ≤ r then [ge (formLam P) (oAt (r - 1)) true] else []) ++
          [ge (oAt r) (formLam P) true, ge (formL P) (oAt (r + m - 1)) true] ++
          (if r + m ≤ n - 2 then [ge (oAt (r + m)) (formL P) true] else [])
        let earc : List Row := (List.range (n - 1)).map (fun t =>
          let j := pts.getD t 0
          if t + 1 ≤ r + m then ge ((formL P).sub (oAt t)) (dist P i (n + j)) false
          else ge ((oAt t).sub (formL P)) (dist P i (n + j)) false)
        let A := pts.take r
        let W := (pts.drop r).take m
        let chains := chainRows P i (A ++ W) ++
          (A.zipIdx.flatMap (fun al => chainRows P al.1 (A.drop (al.2 + 1) ++ W ++ [n + i])))
        ⟨side, r, m, A, W, offs ++ earc ++ chains⟩)))

/-- Wake-up times of the points of A by the walker (from time 1 at `i`). -/
def walkerTA (i : Nat) (A : List Nat) : List Form :=
  ((A.foldl (fun (acc : List Form × Form × Nat) a =>
    let cur := acc.2.1.add (dist P acc.2.2 a)
    (acc.1 ++ [cur], cur, a)) ([], Form.cnst D, i))).1

/-- `T_jw`, `jw = 0..m`: the walker's time at the `jw`-th window point (`T_0` at the end of A). -/
def walkerT (i : Nat) (A W : List Nat) : List Form :=
  let endA := A.foldl (fun (acc : Form × Nat) a => (acc.1.add (dist P acc.2 a), a)) (Form.cnst D, i)
  let res := W.foldl (fun (acc : List Form × Form × Nat) x =>
    let cur := acc.2.1.add (dist P acc.2.2 x)
    (acc.1 ++ [cur], cur, x)) ([endA.1], endA.1, endA.2)
  res.1

/-- Sum of `dist(W[q], W[q+1])` for `q ∈ [k, m-1)` (forward) or `dist(W[q], W[q-1])` for `q ∈ (jw, k]` (back). -/
def fwdWalk (W : List Nat) (k : Nat) : Form :=
  ((List.range (W.length - 1 - k)).map (fun t => k + t)).foldl
    (fun f q => f.add (dist P (W.getD q 0) (W.getD (q + 1) 0))) Form.zero

def backWalk (W : List Nat) (jw k : Nat) : Form :=
  ((List.range (k - jw)).map (fun t => k - t)).foldl
    (fun f q => f.add (dist P (W.getD q 0) (W.getD (q - 1) 0))) Form.zero

/-- The server is late at every remaining window point `W[jw..m-1]`: forward for `k ≤ k0`, back for `k > k0`. -/
def serverLate (i : Nat) (A W : List Nat) (ta : List Form) (jw : Nat) (k0 : Int) : List Row :=
  let m := W.length
  ((List.range m).filter (fun k => jw ≤ k)).flatMap (fun (k : Nat) =>
    let walk := if Int.ofNat k ≤ k0 then fwdWalk P W k else backWalk P W jw k
    let arrs := if A = [] then [(Form.cnst D).add (dist P (W.getD k 0) i)]
      else (A.zipIdx.map (fun al => (ta.getD al.2 Form.zero).add (dist P (W.getD k 0) al.1)))
    arrs.map (fun af => ge (af.add walk) (formK P) true))

/-- `b_i`: how many points after `i` (counterclockwise) are at offset below `L`, from the chosen side `(side, r, m)`. -/
def belowCount (c : Nat × Nat × Nat) : Nat :=
  if c.1 = 0 then c.2.1 + c.2.2 else P.n - 1 - (c.2.1 + c.2.2)

/-- The cyclic order of the 2N points at a leaf, from the chosen sides (as `combinatorial_order` in Python);
`none` if the chosen sides are inconsistent. -/
def combOrder (chosen : List (Nat × Nat × Nat)) : Option (List Nat) :=
  let n := P.n
  let b := chosen.map (belowCount P)
  let bAt := fun i => b.getD i 0
  let below := fun i j => decide (1 ≤ (j + n - i) % n ∧ (j + n - i) % n ≤ bAt i)
  let consistent := (List.range n).all (fun i => (List.range n).all (fun j =>
    i == j || (below i j != below j i)))
  if !consistent then none
  else
    let groups := fun a => (List.range n).filter (fun j => (j + bAt j) % n == a)
    let step := fun (acc : Option (List Nat)) (a : Nat) =>
      match acc with
      | none => none
      | some ord =>
        let g := groups a
        if g.length = n then some (ord ++ [a] ++ (List.range n).map (fun q => n + (a + 1 + q) % n))
        else if g = [] then some (ord ++ [a])
        else
          match g.filter (fun j => !(g.contains ((j + n - 1) % n))) with
          | [st] => some (ord ++ [a] ++ (List.range g.length).map (fun q => n + (st + q) % n))
          | _ => none
    (List.range n).foldl step (some [])

/-- Level 2: Mon and flat-midpoint chains on both halves of every one of the 2N points, and the quadrilateral
inequalities for every four of them, in the cyclic order `ord`; `none` if `ord` is not centrally symmetric. -/
def fullOrderRows (ord : List Nat) : Option (List Row) :=
  let n := P.n
  let m := 2 * n
  let pos := fun u => (ord.findIdx? (· == u)).getD 0
  let ordAt := fun t => ord.getD (t % m) 0
  let symmetric := (List.range m).all (fun u => ordAt (pos u + n) == (u + n) % m)
  if !symmetric then none
  else
    let chains := (List.range m).flatMap (fun u =>
      let k := pos u
      chainRows P u (((List.range (n - 1)).map (fun q => ordAt (k + q + 1))) ++ [(u + n) % m]) ++
      chainRows P u (((List.range (n - 1)).map (fun q => ordAt (k + m - (q + 1)))) ++ [(u + n) % m]))
    let qs := (quads m).flatMap (fun q =>
      let a := ord.getD q.1 0
      let b := ord.getD q.2.1 0
      let c := ord.getD q.2.2.1 0
      let d := ord.getD q.2.2.2 0
      let diag := (dist P a c).add (dist P b d)
      [(dist P a b).add (dist P c d), (dist P a d).add (dist P b c)].filterMap (fun x =>
        if (diag.sub x).nontrivial then some (ge diag x false) else none))
    some (chains ++ qs)

end FreezeTag.Chord
