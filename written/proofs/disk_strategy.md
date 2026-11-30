# Disk Strategy in an arbitrary norm: the close-triple case

Status: written 2026-11-27; strategy simulated on random norms
(`checks/close_triple_check.py`, which draws arc gaps ≤ g1, i.e. the arc-distance
special case of the lemma); three review passes, the third found only two wording
items, applied as stated; fourth pass: all correct. Case II section (Lemmas E, E',
hard core) reviewed separately: all correct after wording fixes. Lemmas S and W and the
circle reduction: two passes, the second found only two wording items, applied as stated.
Lemma W2: reviewed, correct; covering claim C refuted numerically (see Case II). Lemma W3: reviewed, correct after fixes (applied); confirmation pass: all correct. Grid
enumeration against W3 (`wgrid`, `wpert`): code reviewed, correct; one claim about the ties
corrected. Box search and true W3 margin (`wbox`, `checks/true_margin.c`, 2026-11-28): reviewed, all
correct after fixes; the earlier reading of the n = 8 zeros as ties was corrected. Lemma W4 (exact hop), its `w4` mode in
`checks/true_margin.c` and the searches in `runs/w4/`: reviewed (2026-11-28). Five points (Proposition 5):
written and reviewed 2026-11-28, see its section. Six to eight points (Propositions 6 and 7): written
2026-11-28, their finite parts checked exactly, see their section. Nine points (Proposition 9): written
2026-11-29, finite part checked exactly, see its section. Part of step 2 (boundary form, see
`projection.md`). The boundary form for |P| ≤ 9 is formal since 2026-11-30 (Lean 4 with Mathlib, `lean/`),
with no hypotheses (Gołąb's theorem, the bound of Gao and Lau and BCGH Fact 1 are proved in Lean too): the arc searches for
3 to 8 points, Proposition G, Lemma B and the chord search of Proposition 9 are checked by the Lean kernel.

Bonichon, Gavoille, Hanusse and Odak (CCCG 2024, "Euclidean Freeze-Tag Problem on
Plane", Theorem 2, stated and sketched; full proofs are deferred to a full version) treat
the boundary form for l2 with a "Disk Strategy". In its first case the smallest central
angle between consecutive robots p_i, p_{i+1} is at most α₀ = π/11: two robots sweep
angular distance π − β = 2√2 from p_i in each direction, and p_{i+1} itself goes to the
remaining arc of angle 2β around the antipode, β = π − 2√2.
Their second case picks the robot p_j minimizing the angle p_{j−1} p_0 p_{j+1}, so close
triples already appear there, in a different role. Their strategy is stated in Euclidean
angles. This file
redoes the first case with η-arc lengths. The result holds for every norm and is
non-vacuous whenever g1(η) > 0 (defined below), which holds in every norm (Proposition G,
"g1 > 0 in every norm").

## Setting and two facts

η is a norm on R², K = {x : η(x) ≤ 1} its unit disk, ∂K its unit circle, oriented
counterclockwise. Arc lengths along ∂K are measured with η (the η-length of a curve is the
supremum of η-lengths of inscribed polygonal lines). 2L is the η-length of ∂K,
L = π(η) ∈ [3, 4] (Gołąb). Λ = Λ(η) is the BCGH constant; Λ ≤ L by BCGH Fact 1 applied to
an inscribed parallelogram (see the Remark in `projection.md`). Write β = L − Λ ≥ 0 and

  g1 = 2Λ − L − 2 = Λ − β − 2.

For p ∈ ∂K and s ∈ R let p ⊕ s be the boundary point at signed arc distance s from p
(counterclockwise for s > 0).

**Fact H (halves).** p ⊕ L = p ⊕ (−L) = −p. The point reflection x ↦ −x is a rotation by
π, hence orientation preserving, and an η-isometry; it maps the counterclockwise arc from
p to −p onto the one from −p to p. The two arcs together have length 2L, so each has
length L.

**Fact M (monotone walks).** If x_0, …, x_m lie on ∂K in counterclockwise order along an
arc of η-length ℓ from x_0 to x_m, then Σ η(x_{i+1} − x_i) ≤ ℓ. This is the definition
of length (an inscribed polygonal line is not longer than the arc). The same holds
clockwise.

## Lemma CT (close triple)

Let P ⊂ ∂K be finite, |P| ≥ 3, and assume g1 > 0. Suppose some p ∈ P has
counterclockwise neighbour q and clockwise neighbour q' in P (the next points of P along
∂K in each direction) with η(q − p) ≤ g1 and η(q' − p) ≤ g1, such that the
counterclockwise arc from p to q and the clockwise arc from p to q' both have η-length
≤ Λ. (Arc lengths ≤ g1 imply all four conditions by Fact M, since g1 < Λ.) Then
OPT(P) ≤ 1 + Λ.

Proof. Give every r ∈ P its signed arc coordinate c(r) ∈ (−L, L] relative to p, so −p
would have coordinate L and c(q) ∈ (0, Λ]. Since |P| ≥ 3, q ≠ q'. If the clockwise arc
from p to q' has length exactly L (possible only when Λ = L and q' = −p), then all of
P ∖ {p} lies in the counterclockwise half (0, L] = (0, Λ], and the first walk below alone
wakes everybody by time 1 + L = 1 + Λ. Otherwise c(q') ∈ [−Λ, 0). Split P ∖ {p} into

- A⁺ = {r : 0 < c(r) ≤ Λ} (contains q),
- A⁻ = {r : −Λ ≤ c(r) < 0} (contains q'),
- C⁺ = {r : Λ < c(r) ≤ L},
- C⁻ = {r : −L < c(r) < −Λ}.

These sets partition P ∖ {p}, since L = Λ + β ≥ Λ (the point −p, if present, is in C⁺;
C⁺ and C⁻ are empty when β = 0). q is the first element of A⁺ and q' the first element
of A⁻ (in their directions), because they are the neighbours of p.

Schedule. The source moves to p (time η(p) = 1). Of the two robots at p, one walks
counterclockwise through A⁺ in increasing order of c, the other clockwise through A⁻ in
decreasing order of c. When q is woken, its robot walks to the element of C⁺ with the
smallest coordinate and then through C⁺ in increasing order; when q' is woken, its robot
does the same for C⁻ in decreasing order. This is a binary wake-up tree: two robots are
present and split at p, at q and at q'; every other woken robot stays idle.

Times. For r ∈ A⁺ the wake-up time is 1 plus the length of the walk p → q → … → r, which
is ≤ 1 + c(r) ≤ 1 + Λ by Fact M. Symmetrically for A⁻. The robot at q starts at time
1 + η(q − p) ≤ 1 + g1, reaches the first element x of C⁺ after
η(x − q) ≤ η(x) + η(q) = 2 more, and then walks along the arc from x to the last element
of C⁺, which lies inside the coordinate interval (Λ, L] and so has length < β (Fact M).
Its last wake-up is at time ≤ 1 + g1 + 2 + β = 1 + Λ. Symmetrically for C⁻, using
η(q' − p) ≤ g1. ∎

## Variant (close pair)

Assume g0 = 3Λ − 2L − 2 = Λ − 2β − 2 > 0 and |P| ≥ 2. If p has a counterclockwise
neighbour q with η(q − p) ≤ g0 such that the counterclockwise arc from p to q has
η-length ≤ Λ, the same proof works with the robot woken at
q now serving C⁺ ∪ C⁻, which is the counterclockwise coordinate interval (Λ, 2L − Λ) of
length 2β: it walks counterclockwise from the element with the smallest coordinate in
that interval. No condition on the clockwise neighbour is needed. This gives
OPT(P) ≤ 1 + Λ. It is the analogue of BGHO24's first case with the middle hop bounded
crudely by 2. The CCCG text omits their computation; their α₀ = π/11 (arc ≈ 0.286, chord
≈ 0.285, larger than g0 ≈ 0.202) is consistent with bounding the hop by the Euclidean chord,
2 sin(π/22) + 2 sin((2√2 − π/11)/2) + 2β ≈ 0.285 + 1.911 + 0.626 = 2.822 ≤ 2√2, which the
crude bound 2 does not give. For l2, g0 = 6√2 − 2π − 2 ≈ 0.202; but g0 < 0 for some norms (below), where
this variant is vacuous, which is why the close triple is used.

## The regular octagon

For the regular octagon norm (unit disk a regular octagon), each side has η-length
2 tan(π/8) = 2(√2 − 1), so L = 8(√2 − 1) ≈ 3.3137; Λ = 2√2 (maximum over vertex pairs,
which suffices by convexity); hence β = 6√2 − 8 ≈ 0.4853, g1 = 6 − 4√2 ≈ 0.3431 and
g0 = 14 − 10√2 ≈ −0.1421. So the close-pair variant is vacuous there, while the close triple
is not.

Numerically (random search over polygonal norms given by up to 20 vectors aᵢ, i.e. up
to 40-gons, `ftp gsearch`), the regular octagon appears to maximize β and to minimize g0 and g1 over all
norms; this is an observation, not proved. For l2: β = π − 2√2 ≈ 0.3132, g1 = 4√2 − π − 2 ≈
0.5153. No norm with g1 ≤ 0 was found (20 000 random polygonal norms with 3-10 direction pairs
in the simulation, plus the searches); Proposition G below proves g1 > 0 in every norm.

For a strictly convex norm, η(x − q) = 2 forces x = −q, which has coordinate c(q) − L ≤ 0 and
is not in C⁺, so the bound is not attained and the threshold can be enlarged (for the close-pair
variant in l2, BGHO24's α₀ = π/11 > g0 illustrates this). For the regular octagon the bound is attained in the limit: p at distance g1 before a
vertex, q at that vertex, q' at a small negative coordinate (within g1), points at coordinates
Λ + ε and L; then x, −p and −q lie on one edge
(β + g1 = 2(√2 − 1) is exactly the edge length) and the C⁺ robot finishes at
1 + g1 + 2 + β − ε. So for the octagon g1 is sharp for this schedule and is not an artefact of
the crude hop bound. Violations in the negative control of the simulation are rare because
they need such special configurations.

## Case II: what is proved and what remains

Numerically the Lemma CT skeleton without the close-triple assumption (the C⁺ (C⁻) server
starts at the first point of A⁺ (A⁻), or at p if that set is empty, and visits its window
points in the better of the two monotone orders), with the first point p chosen best among
P, never exceeds 1 + Λ on boundary configurations found by `ftp s1search`: polygonal norms
with 3, 4 and 6 vectors, n from 3 to 12, on all configurations and on those without an
arc-close triple. The worst values are ties up to about 10⁻⁹ for several n (not only n = 4),
so the bound of the schedule is attained and "never exceeds" means up to rounding. This is
hill-climbing evidence, not an exhaustive check. In that schedule the
two walks over A⁺ and A⁻ always finish by 1 + Λ (Fact M); only the robots that serve
C⁺ and C⁻ (the open window of arc length 2β around −p) can be late. So the boundary form
would follow from: *for every P ⊂ ∂K some p ∈ P makes the C⁺ and C⁻ servers finish by
1 + Λ.* Lemma CT gives this when p has a close triple. Two more cases are immediate.

**Lemma E (empty window).** If some p ∈ P has no other point of P with coordinate in
(Λ, L] ∪ (−L, −Λ), then OPT(P) ≤ 1 + Λ. Proof: C⁺ and C⁻ are empty, and the two walks
over A⁺ and A⁻ wake everybody by 1 + Λ (Fact M). ∎

**Lemma E' (window only at the antipode).** If the only point of P with coordinate in
(Λ, L] ∪ (−L, −Λ) is −p, then OPT(P) ≤ 1 + Λ. Proof: if A⁺ is nonempty with first element
q, the second robot at q goes straight to −p and arrives at
1 + η(q − p) + η(−p − q) = 1 + η(p − q) + η(p + q) ≤ 1 + Λ, by the definition of Λ (p, q ∈ K).
If A⁺ is empty, the robot that would walk A⁺ goes from p to −p and arrives at 1 + 2 ≤ 1 + Λ
(Λ ≥ 2, take u = v in the definition). The walk over A⁻ is unchanged. ∎

**Fact Mon (monotonicity lemma).** For q ∈ ∂K, the distance η(y − q) does not decrease as y
moves counterclockwise along ∂K from q to −q (and likewise clockwise). This is the
monotonicity lemma of Minkowski geometry (Martini, Swanepoel, Weiss, "The geometry of
Minkowski spaces - a survey. Part I", Expo. Math. 19 (2001), Proposition 31 as recalled by
the reviewer; the number is not confirmed against the paper). Short proof: let y precede z
on that half, z ≠ −q. Then y = a q + c z with a, c ≥ 0 (y lies in the cone of q and z), and
m = y/(a + c) lies on the segment [q, z] ⊂ K, so η(m) ≤ 1 and a + c ≥ 1: the segment [0, y]
contains m. By the triangle inequality, η(y − q) + η(z) ≤ η(y − m) + η(m − q) + η(z − m) + η(m)
= η(y) + η(z − q), and η(y) = η(z) = 1. For z = −q, η(y − q) ≤ 2 = η(−q − q). ∎

**Lemma S (one window point on a side).** Let p ∈ P and let A⁺ be nonempty with first
element q. Every single point x ∈ C⁺ can be reached by the robot that starts at q at time
≤ 1 + η(q − p) + η(q + p) ≤ 1 + Λ. Likewise for C⁻ with q' and A⁻. Proof: c(q) ∈ (0, Λ]
and c(x) ∈ (Λ, L], so x and −p (coordinate L) lie on the counterclockwise half from q to −q
(coordinate c(q) + L > L), with x not after −p. By Fact Mon, η(x − q) ≤ η(−p − q) = η(p + q),
and η(q − p) + η(q + p) ≤ Λ by the definition of Λ. For C⁻: c(x) ∈ (−L, −Λ), the clockwise
half from q' runs from c(q') through −L (= −p) down to c(q') − L < −L, and x comes before −p
on it, so η(x − q') ≤ η(p + q'). ∎

So the robot from q (resp. q') serves its side whenever that side of the window holds at
most one point, with no closeness condition on q. The point −p, if present, is reached by
either robot within 1 + Λ (η(−p − q') = η(p + q')), so it may be served from either side.
If A⁺ is empty, the robot that would walk A⁺ is free at p at time 1: it reaches a single
point of C⁺ by 1 + 2 ≤ 1 + Λ, and serves all of C⁺ (first hop, then a monotone walk) by
1 + 2 + β ≤ 1 + Λ provided g1 ≥ 0; likewise for A⁻ empty.

**Lemma W (sides served separately).** Assume g1 ≥ 0. Call side + of p served if C⁺ holds
at most one point, or A⁺ is empty, or the first element q of A⁺ has η(q − p) ≤ g1 (then the
Lemma CT bound 1 + g1 + 2 + β applies to that side alone); likewise side −. If both sides of some
p ∈ P are served, OPT(P) ≤ 1 + Λ. Proof: the walks over A⁺ and A⁻ finish by 1 + Λ, and
each window side is handled by Lemma S, by the free robot, or by the Lemma CT computation,
independently of the other side. ∎

Lemma W contains Lemmas CT, E and E'. The three per-side mechanisms use different robots
(the robot woken at q, or the free robot at p, for side +; likewise for side −), so the
sides are independent and the schedule is a binary wake-up tree.

**Reduction to the circle and its limits.** The arc relaxation of Lemma W (arc distances ≤ g1
instead of chord distances ≤ g1; arc ≤ g1 implies chord ≤ g1, not conversely) depends only
on the arc coordinates of P and on (L, β). `checks/coverage_1d.py` searches that
one-dimensional question adversarially, always imposing Λ = L − β ≥ 2√2, which holds for
every norm: Λ ≥ 2 sup min(η(u + v), η(u − v)) = 2J(η) and the James constant satisfies
J ≥ √2 in every normed space of dimension ≥ 2 (Gao and Lau, J. Austral. Math. Soc. Ser. A
48 (1990)). With the loose bounds β ≤ 1, g1 ≥ 10⁻⁴ it finds uncovered sets for n ≥ 6 at
parameters far from real norms (β up to about 0.9). With β ≤ 6√2 − 8 and g1 ≥ 6 − 4√2 (the
octagon values, observed extremes over norms, not proved), the command
`python3 coverage_1d.py 7 40 2000 207 0.48529 0.34314` finds an uncovered set of 7 points at
L = 3.3082596, β = 0.4617891 (Λ ≈ 2.8465, g1 ≈ 0.3847), arc coordinates 0.3217585,
2.7778429, 3.2022702, 3.4758086, 6.0854512, 6.5067758, 6.5106908. The example is fragile:
several points sit within about 3·10⁻⁴ of exact antipodes, window membership is
discontinuous there, and the set is covered again at nearby (L, β). Whether some norm has
these L and Λ, and whether the chord criterion leaves it uncovered, is not checked. Random
clustered sampling (`checks/coverage_search.py`, three runs of 30 000 trials with seeds 11, 12, 13,
42 921 tested sets with n ≥ 5 over random polygonal norms) found no uncovered set. So the arc relaxation is
not enough by itself; the remaining cases need chord estimates (the slack Λ − η(q − p) −
η(q + p) of Lemma S, and the walk inside a window half measured by chords).

**Lemma W2 (chord version of W).** Let p ∈ P and let the points of C⁺ be x_1, …, x_m in
increasing order of coordinate. Put w⁺ = 0 if m ≤ 1, and otherwise
w⁺ = min_k max(Σ_{i<k} η(x_{i+1} − x_i), Σ_{i≥k} η(x_{i+1} − x_i)), the time two robots
starting at x_k need to walk monotonically to both ends of C⁺. Call side + served if

- A⁺ is nonempty with first element q and η(q − p) + η(q + p) + w⁺ ≤ Λ, or
- A⁺ is empty and 2 + w⁺ ≤ Λ (in particular whenever m ≤ 1, or g1 ≥ 0, since w⁺ < β).

Likewise side −. If both sides of some p are served, OPT(P) ≤ 1 + Λ.

Proof. The walks over A⁺ and A⁻ finish by 1 + Λ. If q exists, the robot woken at q reaches
the minimizing x_k by 1 + η(q − p) + η(x_k − q) ≤ 1 + η(q − p) + η(p + q) (Fact Mon, as in
Lemma S), and the two robots then at x_k finish C⁺ by w⁺ more. If A⁺ is empty, the free
robot at p reaches x_k by 1 + η(x_k − p) ≤ 1 + 2. Side − is symmetric, with different
robots. ∎

W2 contains W: for m ≤ 1 its condition is η(q − p) + η(q + p) ≤ Λ, true by definition of Λ;
if η(q − p) ≤ g1 then η(q − p) + η(q + p) + w⁺ ≤ g1 + 2 + β = Λ; and an empty A side with
g1 ≥ 0 (the assumption of Lemma W) is covered by the second bullet.

**Claim C is false as a covering statement.** One could hope that for every norm with g1 ≥ 0
and every P ⊂ ∂K with |P| ≥ 5 some p has both sides served in the sense of W2 (for |P| ≤ 3
BCGH give γ₁ = 1, γ₂ = γ₃ = 3; for |P| = 4 their Theorem 3). `ftp w2search` minimizes the margin
max_p min_side (slack − w), with slack = Λ − η(q − p) − η(q + p) on a side with a first point q
and Λ − 2 − w on an empty side. On all boundary sets it only reaches 0 (n from 5 to 12, norms
with 4, 6 and 8 vectors): any p with at most one point in each window half has margin equal to
its slack ≥ 0, and the search drives that slack to 0. Restricted to sets where every p has a
doubly occupied window half (`ftp w2dsearch`), it finds a counterexample to the covering claim: n = 7, a norm given by 8 vectors of which 8 of
the 16 facets are active (an octagon close to the regular one, L = 3.3125, Λ = 2.8531),
W2 margin −0.0099 (`runs/w2_uncovered_n7.txt`, produced by `./ftp w2dsearch 7 8 91 8 4000`;
the example is rare, other seeds and longer runs did not find one). It was confirmed by an
independent Python recomputation, but it is not certified in exact or interval arithmetic,
and its real robustness is only about 5.5·10⁻⁵ in arc coordinate: seen from two of the points,
one window point sits just above coordinate Λ, and if it were just outside the window those
points would be covered. At that set the
schedule with the best p still finishes 0.43 before 1 + Λ: W2 is lossy, e.g. because it bounds the hop
from q to the window by η(p + q) and the free hop from p by 2, while the true distances to
window points can be smaller by up to β. Lemma W itself (chord version, `ftp wsearch`) is
violated for n ≥ 7 with margin about −0.04 to −0.05, again with schedule slack 0.3 to 0.6.

**Lemma W3 (the walker may take the start of the window).** Let p ∈ P, let a_1, …, a_r be the
points of A⁺ in increasing order and x_1, …, x_m those of C⁺. For 0 ≤ j ≤ m let
T_j = 1 + η(a_1 − p) + Σ η(a_{i+1} − a_i) + η(x_1 − a_r) + Σ_{i<j} η(x_{i+1} − x_i) be the time at
which the walker of A⁺, continuing past a_r, wakes x_j (for j = 0 only the A⁺ part; with p in
place of a_r if r = 0). Side + is served if for some j: T_j ≤ 1 + Λ (when j ≥ 1), and the
remaining points x_{j+1}, …, x_m are served as in Lemma W2 by the robot woken at q = a_1, with
w⁺ computed for the remaining points only (nothing to do if j = m). If r = 0 the walker is the
free robot at p, so only j = 0 (Lemma W2) or j = m (it walks all of C⁺) is allowed. Likewise side −. If both sides of some p are served, OPT(P) ≤ 1 + Λ.

Proof. The walker's wake-up times are exactly the partial sums T, so it finishes by 1 + Λ. The
robot from q reaches any remaining window point by Fact Mon as in Lemma S (it is still in C⁺),
and the split at x_k is as in W2. Different robots serve the walker part, the window remainder
and the other side; for r = 0 only one robot acts on the side, by the restriction on j. ∎
(j = 0 is Lemma W2.)

Evidence. `ftp weval runs/w2_uncovered_n7.txt` gives W2 margin −0.0099 and W3 margin +0.439 at
the W2 counterexample (confirmed by an independent recomputation). Directed searches against W3
(`w3search`; `w3dsearch`, which keeps only sets where every p has a doubly occupied window half;
`w3hsearch`, which in addition keeps only sets where Lemma CT applies at no p) found no negative
margin. Short runs gave minima about 0.3431 = 6 − 4√2 in the `w3hsearch` class and about 0.25 in
the `w3dsearch` class, but longer station runs (12 restarts of 5000 steps, n from 7 to 12, norms
with 4 to 10 vectors) reached W3 margins of about +6·10⁻⁷ in the `w3hsearch` class (n = 8). These
searches minimize the margin of `wcore`, which is 0 at many sets where W3 has nothing left to do
(see "True W3 margin" below), so these small values need not be ties. This is weak evidence: it is
non-exhaustive hill-climbing, and `w2hsearch` runs in the same class returned W2 margins of +0.26
or more although the class contains the W2 counterexample (margin −0.0099), so these searches are
known to miss rare sets. For n = 6 the 3000-step runs did not reach the `w3hsearch` class, a
longer run did (margin 0.62).

Grid enumeration. `ftp wgrid <norm> <n> <M> <i0> <i1>` enumerates all n-subsets of the M-point
grid of arc coordinates (step h = 2L/M, M even, so antipodes are grid points) with smallest index
in [i0, i1), skips sets covered by Lemma S or Lemma CT and computes the W2 and W3 margins of the
rest; `checks/grid_summary.py` sums the outputs and checks completeness (total = C(M, n)). Norms:
the regular 2k-gons for k = 4 (the octagon), 5, 6, 8, 32 and the norms stored in
`runs/w2_uncovered_n7.txt` and `runs/w3d_n6.txt`; (n, M) ∈ {(5,128), (6,128), (7,96), (7,128),
(8,96), (9,64), (10,64)}. All 49 groups are complete (4613 jobs, 2.97·10¹² sets; summary in `runs/grid/SUMMARY.txt`).
Lemmas S and CT leave 1.31·10⁷ sets, in 28 of the 49 groups; in the other 21 they cover every grid
set. Here and in the box search below, "W2 margin" and "W3 margin" are the values of `wcore`, a
lower bound on the true margin with the same sign (see "True W3 margin" below). No W3 margin is
below −10⁻⁹ (the smallest is −2.2·10⁻¹⁶, a rounded zero), and no W2 margin is either: the station
binary counted margins < 0 strictly and reported 167 for the octagon at n = 8, but that group's
minimum is −3.3·10⁻¹⁶, so all of them are rounded zeros. Apart from the zeros below, the smallest
W3 margins are +0.0059 (norm of `runs/w2_uncovered_n7.txt`), +0.0091 (regular
64-gon) and +0.0186 (norm of `runs/w3d_n6.txt`), all at n = 8, M = 96, the tightest size in every
norm where it has a hard core.

The smallest W3 margins are exact zeros of `wcore`, all at n = 8, M = 96 in the octagon and the regular
16-gon (48 chunk minima), e.g. octagon indices 0 1 24 25 50 51 75 76: four pairs of neighbouring
points about a quarter of the circle apart. `ftp wpert` (random perturbations of every point
within ±h, kept in the hard core, then a greedy descent in the same box) found no negative
margin around any of the 48. For the octagon example the margin is ≥ 0 on the whole sampled box
and exactly 0 on the open part where the two points on octagon vertices (indices 0 and 24) move
forward onto the next edge; the base configuration lies on the boundary of that part. The zero
is a flat piece of the norm: for p = point 0 on the edge with facet functional g' and q' = point
76 on the edge with facet functional g, η(q' − p) and η(q' + p) are attained by two facets whose
sum and difference are √2·g and √2·g', so η(q' − p) + η(q' + p) = √2·g(q') + √2·g'(p) = 2√2 = Λ
as long as p and q' stay on those edges. The W3 server bound then has slack exactly 0, while the
exact optimum of the base configuration is 3.0690 < 1 + Λ = 3.8284 (`ftp eval`). But W3 is not
tight there: at point 0 the walker of A⁻ takes both window points of that side (margin +0.057), so
the server has nothing to do, and the 0 is the server slack that `wcore` reports for an empty
remainder (see "True W3 margin" below); the true W3 margin of the set is +0.690. The same descent from the W3 minimum of every grid
chunk with a nonempty hard core found no negative margin: 1284 of 1305 runs (smallest +0.0042,
apart from zeros); in the other 21 the minimum set has an exact antipodal pair, which the grid counts
in the + window half, and none of the 20000 samples around it was in the hard core.

Limitation, with a calibration. The grid misses violations that are thin compared with h. In the
norm of `runs/w2_uncovered_n7.txt` the smallest W2 margin on the grid is +0.30 (n = 7, M = 96) and
+0.335 (M = 128), although that norm has a W2 counterexample at n = 7 (margin −0.0099): it is
5.5·10⁻⁵ thin and h ≈ 0.052 at M = 128 (two of its points are 0.2 h apart). `ftp wpert2` (the same
procedure for the W2 margin) started from the nearest grid point (indices 31 39 40 48 95 104 112,
itself outside the hard core; about 1 % of the samples fall in the hard core) reached W2 margins
from −0.006 to −0.010 in three seeds, while started from the W2 minima of the 61 grid chunks it
stayed at +0.27 or more. So the enumeration rules out W3 violations that fill a box of size about h
around a grid point; thin violations, like the W2 one, are not excluded, and descending from chunk
minima is no substitute for descending around every grid point.

Boxes. For an n-subset I = {i_1 < … < i_n} of the M-point grid (h = 2L/M, M even) its box is the
set of configurations of n distinct points with one point in each arc interval
[i_a h − h, i_a h + h]. Such a configuration is order-preserving if the cyclic order of its points
along ∂K is the cyclic order of the indices.

**Lemma B (the boxes cover every set without CT).** Assume g1 > 0 and 2h ≤ g1. Let P ⊂ ∂K,
|P| = n ≥ 3, be a set at which Lemma CT applies at no point. Then P is an order-preserving
configuration in the box of some n-subset of the grid.

Proof. If both arc gaps at a point r ∈ P (to its neighbours along ∂K) are ≤ g1, then the
neighbours lie within arc g1 < Λ and, by Fact M, within distance g1, so Lemma CT applies at r.
Hence no point of P has both adjacent gaps ≤ g1; in particular some gap exceeds g1. Number the
points s_1 < s_2 < … < s_n < s_1 + 2L along a lift of ∂K to the line so that the gap from s_n to
s_1 + 2L exceeds g1. Let k_a = ⌊s_a / h⌋, i_1 = k_1 and i_a = max(k_a, i_{a−1} + 1). We claim
i_a ∈ {k_a, k_a + 1}. If i_{a−1} = k_{a−1}, then i_a ≤ k_a + 1 since k_{a−1} ≤ k_a. If
i_{a−1} = k_{a−1} + 1 (so a ≥ 3), then i_{a−2} = k_{a−1} and i_{a−2} ≤ k_{a−2} + 1, so
s_{a−1} − s_{a−2} < (k_{a−1} + 1 − k_{a−2}) h ≤ 2h; if moreover i_a ≠ k_a, then k_a ≤ k_{a−1} + 1
and s_a − s_{a−1} < 2h, so both gaps at s_{a−1} are below 2h ≤ g1, which was excluded. So
i_a = k_a or i_a = k_a + 1, hence s_a − i_a h ∈ [−h, h). The i_a increase strictly with s_a, and
s_n < s_1 + 2L − g1 ≤ s_1 + 2L − 2h gives k_n ≤ k_1 + M − 2, so i_n ≤ k_1 + M − 1 < i_1 + M: the
residues of the i_a modulo M are distinct and in the cyclic order of the points. So P is an
order-preserving configuration in the box of this n-subset. ∎

**Lemma B' (boxes that can be skipped).** Assume g1 > 0 and 2h ≤ g1, so 2h < Λ ≤ L and the padded
intervals below do not wrap around. A point of a box lies within arc h of its grid position, so
every arc offset between two points differs from the grid offset by at most 2h and, by Fact M,
every distance η(x − y) differs from the distance between the grid positions by at most 2h. For
p ∈ I let c_j ∈ (0, 2L) be the counterclockwise grid offset of j ∈ I from p, and let up = min c_j
(attained at j₊) and dn = min (2L − c_j) (attained at j₋).
(i) If at most one j has c_j ∈ (Λ − 2h, L + 2h] and at most one has c_j ∈ (L − 2h, 2L − Λ + 2h),
then in every configuration of the box each window half of p holds at most one point, so Lemma S
applies at p.
(ii) If up + 2h ≤ Λ, dn + 2h ≤ Λ, η(x_{j₊} − x_p) + 2h ≤ g1 and η(x_{j₋} − x_p) + 2h ≤ g1 (x denoting
grid positions), then Lemma CT applies at p in every order-preserving configuration of the box:
there the counterclockwise neighbour of p is the point of j₊, its arc from p is at most
up + 2h ≤ Λ and its distance from p at most g1; likewise clockwise. Without order preservation
this can fail, because a point within 2h of p can pass it.
`box_covered` in `src/ftp.c` skips a box when (i) holds for some p, or when (ii) holds for some p
with the distance bound required for every j with c_j ≤ up + 4h, c_j ≥ 2L − 2h, 2L − c_j ≤ dn + 4h
or c_j ≤ 2h, a set that contains j₊ and j₋, so the test is stricter than (ii). By Lemma B every
point of the hard core is an order-preserving configuration in the box of some grid subset, and by
Lemma B' that box is not skipped. So the boxes searched by `ftp wbox` contain the whole hard core;
the search inside each box (random samples and descent over the whole box, as in `wpert`) is
heuristic, and a negative margin found anywhere in the hard core is a genuine W3 failure.

Box search (status: numerical). `ftp wbox <norm> <n> <M> <i0> <i1> <trials> <iters> <seed> <shards>
<shard>` goes through the n-subsets of the grid with smallest index in [i0, i1), skips boxes by
Lemma B' and in every other box draws `trials` uniform random configurations of the box (each point
independently within h of its grid position, not restricted to order-preserving ones), then runs a
descent of `iters` steps that keeps every point within h of its grid position and stays in the
hard core; it records the smallest W3 margin met in the hard core. Since a negative margin is a W3
failure for any configuration, leaving the order free does not affect soundness. Two reductions
keep the work finite. Symmetry: the search uses the smallest shift of the arc grid that is a
symmetry of the norm, d = M/gcd(M, 2k) nodes for the regular 2k-gon (`symmetry_step` finds it
numerically) and M/2 for the two file norms, which are central. It searches one box per orbit; the
orbit representative has smallest index below d, so chunks with smallest index ≥ d hold no
representative and are only counted, and in the other chunks the non-representatives are skipped.
`checks/sym_check.c` checks this on eight groups: the representative test against brute force,
invariance of `box_covered` and of the core flag and margin of the grid set under the shift, orbit
sizes adding up to the number of open boxes, and the core flag and margin on 10⁶ random
configurations per group.
The one exception is the core flag of grid sets with an exact antipodal pair (3536 sets in one
group, a rounding tie), so for such sets the count of boxes with core can depend on the
representative. Shards: `<shards> <shard>` keeps the subsets whose position in the chunk
enumeration is `shard` modulo `shards`, so K shards add up to the chunk.

Calibration: `ftp wbox2`, the same search for the W2 margin, over the whole grid in the norm of
`runs/w2_uncovered_n7.txt` at n = 7 with 2000 trials and 5000 steps, finds the thin W2
counterexample at M = 96 and at M = 128: 59 boxes with W2 < 0 at M = 96 (smallest −8.3·10⁻³) and
187 at M = 128 (smallest −1.12·10⁻²), all in chunks 22-24 and 30-32 next to the known
counterexample, presumably the same region and not new failures. The single-box search `ftp
wpert2` around the nearest grid set found it with all five seeds at M = 128 (`runs/box/base.txt`);
an earlier five-seed box test, whose outputs were not kept, found it in 4 of 5 runs at M = 96 and
in 1 of 5 at M = 64. So the main run uses M = 96 and 128.

Main run (station, 2026-11-28, 2000 trials and 5000 steps per box): the seven norms of the grid
enumeration and (n, M) ∈ {(5,128), (6,128), (7,96), (7,128), (8,96)}. Sizes n = 9 and 10 only had
M = 64 in the grid enumeration, where the calibration is weak (1 of 5), so they were not run. Of
the 35 groups, 33 ran and 31 are complete (total = C(M, n)): every group with n ≤ 7, and the
octagon, the 10-gon and the 12-gon at n = 8. At n = 8 the 16-gon and the 64-gon miss their chunk
with smallest index 0 (91.7 % of the subsets counted). Going by the growth of the neighbouring
chunks, that chunk holds most of their open boxes (an estimate; in the complete octagon group chunk
0 has 2.09·10⁷ of the 3.98·10⁷ open boxes). The two file norms at n = 8 were not run: by an
estimate, each needs hundreds of CPU hours. Over the 33 groups that ran, 8.15·10⁷ boxes were
searched (orbit representatives), the search reached the hard core in 2.12·10⁷ of them, and no W3
margin is below −10⁻⁹. Summary: `runs/box/SUMMARY.txt`.

At n ≤ 7 the smallest W3 margin is +0.343 (octagon), the other norms with a hard core in some box
have +0.39 or more, and at n ≤ 7 no box of the 10-gon or the 12-gon reaches the hard core. At
n = 8 the reported minimum in each of the five polygon norms (two of the groups incomplete) goes
down to about 0: −2.2·10⁻¹⁶ (octagon), +4.4·10⁻¹⁶ (16-gon), +7.3·10⁻⁷ (64-gon), +9.7·10⁻⁶
(10-gon), +1.1·10⁻⁴ (12-gon). Each time the configuration is four pairs of close points (within
about 1.4 h; in the octagon one pair is 4.5 h apart), the pairs roughly a quarter of the perimeter
apart, like the grid sets above. `checks/verify_box.c` recomputes each minimum from the reported
subset and offsets (rounded to 6 digits, so the octagon gives 0 and the 64-gon +7.35·10⁻⁷): all
five are in the hard core, with exact optima from 3.000 to 3.024 against 1 + Λ from 3.828 to
3.928. These are not ties of W3. At the points where the true margin of the set is attained (in
the octagon points 0 and 5, +0.81), the side with `wcore` margin about 0 has an empty window half
or a remainder emptied by the walker, and the 0 is the server slack that `wcore` reports there; at
some other points the true margin is also about 0. The true W3 margin of the five sets is +0.76
to +0.93 (`checks/true_margin.c`, below).

What this shows: in every box where it ran, the search found no W3 failure, and the same search
finds the thin W2 counterexample. It is not a proof of W3. The search inside a box is heuristic,
only finitely many norms were tried, and n ≥ 9, the two unfinished groups and the two groups not
run at n = 8 are not covered. The descent minimized the margin of `wcore`, which can stall at its
artificial zeros.

True W3 margin (status: numerical). In `wcore` the margin of a side with an empty window half, or
of a split where the walker takes all window points, is capped by the server slack Λ − η(q − p) −
η(q + p) (Λ − 2 if the A side is empty). That keeps the searches off plateaus and never changes the
sign, but the value can be 0 where W3 imposes no condition. `checks/true_margin.c` (`w3` mode)
computes the margin with no condition from an empty part and searches for its minimum over sets
where every point has a doubly occupied window half (random restarts and descent; `local` mode for
a local search around a set). In the octagon, the 10-, 12- and 16-gon and the two file norms the
minimum found is equal to g1 at n = 6 and 7 (g1 = 6 − 4√2 in the octagon), +0.30 to +0.55 at n = 8,
and it tends to decrease with n. In the octagon it reaches +1.4·10⁻⁸ at n = 17 and +1.6·10⁻⁸ at n =
20 (`runs/w3_tight_octagon_n17.txt`, `runs/w3_tight_octagon_n20.txt`), and the local search
converges to 0 from above without crossing it. The n = 17 set has seven points (at six vertices)
within about 10⁻⁸ of octagon vertices and three pairs of points less than 10⁻⁷ apart; its exact
optimum is 3.2426 < 1 + Λ = 3.8284. The infimum 0 is not attained: it is approached as the three
pairs merge and points approach vertices, and the merged set of 14 points has true margin +0.08 (it
leaves the class of sets where every point has a doubly occupied window half). So in the octagon W3
is numerically tight at n = 17 and 20 (n = 18 reached +0.006 with `./true_w3 search poly:4 18 100
100000 12`, the first version of the tool in commit 34ac20c; the rewritten `checks/true_margin.c`
takes another descent path and gives +0.024 there, while it reproduces the margins of the saved
sets), although at the n = 17 set the problem itself has slack 0.59: a proof of W3 would have to be
exact near such degenerate sets, and W3 may fail near them (no negative value was found). In
shorter runs the other norms stayed at +0.04 or more (n ≤ 20; the 10- and 12-gon only up to n =
12).

**Lemma W4 (the server's hop measured exactly).** Let p, a_1, …, a_r, x_1, …, x_m and T_j be as
in Lemma W3, and let t_i = 1 + η(a_1 − p) + Σ_{l<i} η(a_{l+1} − a_l) be the time at which the
walker of A⁺ wakes a_i. Side + is served if m = 0, or if for some j ∈ {0, …, m} both hold:

- (walker) T_j ≤ 1 + Λ, if j ≥ 1;
- (server) if j < m, there are a split index k ∈ {j + 1, …, m} and a server with start s and
  start time t such that t + η(x_k − s) + max(D⁻, D⁺) ≤ 1 + Λ, where
  D⁻ = Σ_{j<l<k} η(x_{l+1} − x_l) and D⁺ = Σ_{k≤l<m} η(x_{l+1} − x_l). The server is the robot
  woken at q = a_1 (s = q, t = t_1), or, if r = 0, the free robot at p (s = p, t = 1).

If r = 0, only j = 0 or j = m is allowed. Side − is defined in the same way. If both sides of some
p are served, OPT(P) ≤ 1 + Λ.

Proof. The walker of A⁺ wakes a_1, …, a_r at the times t_i ≤ 1 + Λ (Fact M: its walk is not
longer than the arc (0, Λ]) and then x_1, …, x_j at the times T_j, so the walker condition bounds
its last wake-up. The robot woken at q takes no part in that walk. It leaves q at time t_1 and
wakes x_k at time t_1 + η(x_k − q). The two robots then at x_k walk x_k → x_{k−1} → … → x_{j+1}
and x_k → x_{k+1} → … → x_m, which takes D⁻ and D⁺ more. If r = 0, the robot of p that is not used
on side − does this (j = 0), or it is the walker and walks all of C⁺ (j = m). Side + uses the
walker, the robot woken at q or the free robot, and the robot woken at x_k; side − uses its own
robots. Every robot starts from the point where it was woken, so the schedule is a binary wake-up
tree, and every wake-up time is at most 1 + Λ. ∎

The robots woken at a_2, …, a_r could serve as well, but they never do better: by the triangle
inequality t_1 + η(x_k − a_1) ≤ t_1 + η(a_i − a_1) + η(x_k − a_i) ≤ t_i + η(x_k − a_i). So the
gain over Lemma W3 is only the exact hop: η(x_k − q) in place of the bound η(p + q) of Lemma S
(Fact Mon), and η(x_k − p) in place of 2 when r = 0. In particular W4 contains W3. At the n = 17
set where the true W3 margin is +1.4·10⁻⁸ (`runs/w3_tight_octagon_n17.txt`) the true W4 margin is
+0.329 (`checks/true_margin.c`, which computes both: `./true_margin local w4 poly:4 1 0 <s>`).

Evidence for Claim W4 below (status: numerical). `runs/w4/run.sh` searches the true W4 margin in
the seven norms of the grid enumeration at n = 5, …, 10, 12, …, 20 (even n above 10), and jointly
over the points and polygonal norms of k = 4, 6, 8, 10 vectors at n = 6, 8, …, 16;
`runs/w4/heavy.sh` repeats the octagon at n = 10, …, 16 with two seeds and longer runs, and the
joint search at k = 4, 6, 8, n = 10, 12, 14. No negative margin was found. The smallest values are
+0.090 (octagon, n = 12, both seeds) and +0.088 (joint search, k = 4, n = 12, at an irregular
octagon with L = 3.3137, Λ = 2.8326). By n the octagon minima are +0.586, +0.343, +0.343, +0.303,
+0.295, +0.201 for n = 5, …, 10, +0.230 at n = 11, +0.090 at n = 12 and between +0.136 and +0.179
for n = 13, 14, 15, 16, 18, 20; the other fixed norms stay at +0.13 or more, and the joint searches
at +0.088 or more. At n = 6 and 7 the minimum equals g1 in six of the seven norms, as for W3 (the
64-gon gives +0.537 against g1 = 0.513). These values are upper bounds on the minimum, and the runs
are not converged: the longer runs lowered the octagon at n = 14 from +0.212 to +0.137 and at n =
16 from +0.175 to +0.152, the values at n = 18, 20 and for the other fixed norms come from one seed
with 40 restarts, and n = 17, 19 and n > 20 were not searched (Case II allows n ≤ 38 in the
octagon). Still, at equal effort W3 and W4 differ clearly: `./true_margin search w3 poly:4 20 40
60000 31` reaches +2.3·10⁻⁷, the same search for W4 +0.178. Like every search here, these runs can
miss rare or thin sets (see the calibration above); a box search against W4 has not been run.

**Hard core (open), final form.** It suffices to show that for every P ⊂ ∂K with |P| ≥ 10 (|P| ≤ 4
is BCGH, |P| = 5 is Proposition 5, |P| = 6, 7, 8 are Propositions 6 and 7 and |P| = 9 is Proposition 9
below) some p is served
on both sides in the sense of Lemma W4 (Claim W4). The same statement
with Lemma W3 in place of W4 would also suffice and held in all searches (the whole grid
enumeration; the box search where it ran, 33 of 35 groups, two of them incomplete, n ≤ 8; caveats
above about rare and thin sets), but W3 is numerically tight in the octagon at n = 17 and 20 (true
W3 margin above), so the claim is stated for W4. This is sufficient, not necessary, for the
boundary form.

## Five points

Status: written 2026-11-28, independently reviewed (Claude Fable 5.2): correct, wording fixed in two
passes; numerically checked (`checks/n5_check.c`). The statement for |P| = 5 is formal (`lean/`, 2026-11-30)
through the arc search for five points, not through the argument below.

**Window graph.** For distinct x, y ∈ P write x ~ y if y lies in the window of x, i.e. its arc
coordinate relative to x lies in (Λ, 2L − Λ). Equivalently y = −x ⊕ δ with δ ∈ (−β, β) (Fact H),
and then y ∈ C⁺(x) iff δ ≤ 0 and y ∈ C⁻(x) iff δ > 0. The relation is symmetric: the coordinate
of x relative to y is 2L minus that of y relative to x. Say that Lemma S applies at p if each of
C⁺(p) and C⁻(p) holds at most one point; then both sides of p are served in the sense of Lemma W2
with m ≤ 1 (by Lemma S, or by the free robot within 1 + 2 ≤ 1 + Λ when the A side is empty),
without any condition on g1.

**Fact G.**
(a) 2β < Λ and β < L/2. Indeed, Λ ≥ 2√2 (the James constant is at least √2, see "Reduction to
the circle") and L ≤ 4 (Gołąb), so 3Λ > 8 ≥ 2L, i.e. 2β = 2L − 2Λ < Λ; and Λ > 2 ≥ L/2.
(b) The window graph has no triangle. If y and z lie in the window of x, they lie in an open arc of length 2β, so
their shorter arc distance is less than 2β < Λ, while y ~ z needs it to exceed Λ.
(c) If Lemma S applies at no point, every point has at least two neighbours.

**Lemma F (free robot, two window points).** Let p ∈ P have A⁺ empty and exactly two points
x_1, x_2 in C⁺, in increasing coordinate. The free robot at p, walking p → x_1 → x_2, wakes x_2 by
time 1 + Λ. Likewise on side − (walking clockwise).

Proof. Moving counterclockwise from x_1, one meets x_2, then −p (coordinate L ≥ c(x_2)), then −x_1
(coordinate c(x_1) + L > L), all on the half from x_1 to −x_1. By Fact Mon,
η(x_2 − x_1) ≤ η(−p − x_1) = η(p + x_1), so the walk takes at most
η(x_1 − p) + η(x_1 + p) ≤ Λ. On side − the points have coordinates in (L, 2L − Λ); the first one
met clockwise, x_1, has the larger coordinate, and clockwise from x_1 one meets x_2, −p, −x_1 in
this order, so the same bound holds by Fact Mon clockwise. ∎

**Proposition 5.** For every norm and every P ⊂ ∂K with |P| = 5, OPT(P) ≤ 1 + Λ. More precisely,
some p is served on both sides in the sense of Lemma W3: by Lemma S (or its free-robot remark), by
Lemma F, or trivially when a window half is empty.

Proof. If Lemma S applies at some point, we are done. Otherwise, by Fact G the window graph on the
five points has no triangle and minimum degree at least 2. Such a graph is a 5-cycle or K_{2,3}: a
non-bipartite one contains an odd cycle, which here is a 5-cycle, and adding any edge to a 5-cycle
makes a triangle; a bipartite one with minimum degree 2 on 5 vertices is K_{2,3}.

No 5-cycle. Let x_1 ~ x_2 ~ … ~ x_5 ~ x_1 and write x_{i+1} = −x_i ⊕ δ_i with δ_i ∈ (−β, β)
(indices mod 5). Then x_1 = x_1 ⊕ (5L + Σδ_i), so Σδ_i is an odd multiple of L, and
|Σδ_i| < 5β < 5L/2 gives Σδ_i = ±L. The window of x_i holds exactly x_{i−1} and x_{i+1}. Here
x_{i+1} ∈ C⁺(x_i) iff δ_i ≤ 0, and x_{i−1} = −x_i ⊕ (−δ_{i−1}) (from −x_i = x_{i−1} ⊕ δ_{i−1}),
so x_{i−1} ∈ C⁺(x_i) iff δ_{i−1} ≥ 0. Lemma S fails at x_i, so both lie in one half: δ_i ≤ 0 ≤ δ_{i−1}
or δ_i > 0 > δ_{i−1}. Hence a positive δ_i has a negative predecessor δ_{i−1}, and a negative
δ_{i−1} has a positive successor δ_i. On a cycle of length 5 the positive terms are therefore
pairwise non-adjacent, so there are at most 2 of them; each negative term is followed by its own
positive term, so there are at most 2 negative terms too. If Σδ_i = L, then L < 2β (at most two
positive terms, each below β); if Σδ_i = −L, then likewise L < 2β. Both contradict β < L/2.

K_{2,3}. Let U = {u, v} be the part of size 2 and X the part of size 3. Every point of X is
adjacent to u and v and to nothing else, so its window holds exactly u and v, and since Lemma S
fails there, u and v lie in the same half of it. X lies in the window of u, an open arc of length
2β; call its points a, b, c in counterclockwise order along that arc. Relative to a, the
coordinates of b and c lie in (0, 2β); let γ ∈ (0, 2β) be that of c.

- If u, v ∈ C⁺(c), take p = c. C⁻(c) holds no point. Relative to c, a and b have coordinates in
  (−2β, 0) ⊂ [−Λ, 0), so they lie in A⁻(c), and A⁺(c) is empty. One robot of c walks A⁻(c) by
  time 1 + Λ (Fact M); the other wakes u and v by time 1 + Λ (Lemma F).
- If u, v ∈ C⁻(c), their coordinates relative to c lie in (L, L + β), so relative to a they lie in
  (L + γ, L + γ + β) ⊂ (L, L + 3β), and 3β < 3L/2 < L + Λ. So they are not in C⁺(a), whose
  coordinates are (Λ, L]; hence u, v ∈ C⁻(a). Take p = a: C⁺(a) holds no point, b and c lie in
  A⁺(a), A⁻(a) is empty, and the mirror of the first case applies. ∎

By the corollary of `projection.md` (sets in convex position reduce to boundary sets), the same
bound holds for every 5-point set in convex position in K. Only Lemma S, Lemma F, Facts H, M and
Mon, the definition of Λ, Λ ≤ L, Λ ≥ 2√2 and L ≤ 4 are used; g1 does not appear.

Check. `checks/n5_check.c` draws random polygonal norms (2 to 10 vectors) and random 5-point sets
(two clusters of nearly antipodal points, and 30 % uniform sets). Over 5000 norms and 9.2·10⁶
sets with distinct points where Lemma S applies nowhere (`./n5_check 5000 40000 2`), the window
graph never has a triangle and is always K_{2,3} (two non-adjacent vertices of degree 3), never a
5-cycle; the point chosen by the rule of the proof (c if u, v ∈ C⁺(c), else a) is always served,
the free walk ending at least 0.54 before 1 + Λ; and the true W3 margin is never negative.

## g1 > 0 in every norm

Status: written 2026-11-28 (the reduction), certified by computer (the finite-dimensional
inequality, `checks/g1_certify.c`); overall status written. Formal since 2026-11-30 (`lean/`, `propG`, given
BCGH Fact 1 and the bound of Gao and Lau), with the finite inequality checked by kernel boxes.

**Proposition G.** For every norm on R², g1 = 2Λ − L − 2 > 0.09.

Proof. *The extremal pair.* By compactness there are u, v ∈ K with η(u + v) + η(u − v) = Λ.
Put A = η(u + v), B = η(u − v), and take linear functionals f₊, f₋ of dual norm 1 with
f₊(u + v) = A and f₋(u − v) = B. They are linearly independent: two dependent functionals of dual
norm 1 are ± each other, and Λ ≥ 2√2 > 2 (James constant) rules out both. If f₊ = f₋, then
2f₊(u) = A + B = Λ > 2 although f₊(u) ≤ η(u) ≤ 1; if f₊ = −f₋, then 2f₊(v) = Λ likewise. So
(a, b) = (f₊(x), f₋(x)) are linear coordinates on the plane. Only u, v ∈ K is used below.

*A circumscribed octagon.* The convex function F(x) = η(x + v) + η(x − v) attains its maximum over
K at u, and f₊ + f₋ is a subgradient of F at u. Hence (f₊ + f₋)(x − u) ≤ F(x) − F(u) ≤ 0 for x ∈ K,
and with K = −K, |(f₊ + f₋)(x)| ≤ s_u := (f₊ + f₋)(u) on K. In the same way
G(y) = η(u + y) + η(u − y) attains its maximum at v with subgradient f₊ − f₋, so
|(f₊ − f₋)(y)| ≤ s_v := (f₊ − f₋)(v) on K. Also |f±| ≤ η ≤ 1 on K. So K lies in the octagon
R = {|a| ≤ 1, |b| ≤ 1, |a + b| ≤ s_u, |a − b| ≤ s_v}.

*An inscribed octagon.* K′ = conv(±u, ±v, ±(u + v)/A, ±(u − v)/B) ⊂ K, so η is at most the gauge
γ of K′. By Fact 1 of BCGH (the perimeter in a norm is monotone under inclusion of convex sets),
2L = Per_η(K) ≤ Per_η(R) ≤ Per_γ(R).

*Coordinates.* With α = f₊(u − v) and β = f₋(u + v), in the coordinates (a, b):
u = ((A + α)/2, (β + B)/2), v = ((A − α)/2, (β − B)/2), (u + v)/A = (1, β/A), (u − v)/B = (α/B, 1),
s_u = (A + B + α + β)/2 and s_v = (A + B − α − β)/2. Since s_u + s_v = Λ > 2, R has, going
counterclockwise from a = 1, a side on a = 1 and a side on b = 1, both of coordinate length
ℓ = min(1, s_u − 1) − max(−1, 1 − s_v) ≥ 0, a cut (2 − s_u)₊ (−1, 1) of the corner (1, 1) and a cut
(2 − s_v)₊ (−1, −1) of the corner (−1, 1). So
Per_γ(R)/2 = ℓ (γ(1, 0) + γ(0, 1)) + (2 − s_u)₊ γ(1, −1) + (2 − s_v)₊ γ(1, 1).
For any two of the points p, q among u, v, (u + v)/A, (u − v)/B and d = λp + μq, γ(d) ≤ |λ| + |μ|.

*Constraints.* A + B = Λ ≥ 2√2; A, B ≤ 2; |α| ≤ B and |β| ≤ A (dual norm 1); the coordinates of u
and v lie in [−1, 1]; s_u, s_v > 0 (indeed s_u, s_v ≤ 2 because |f±| ≤ 1 on K, so
s_u, s_v ≥ Λ − 2 > 0; then ℓ = Λ − 2 and the cuts are 2 − s_u, 2 − s_v, and the general formulas
with min, max and (·)₊ matter only for boxes of the parameter space); and K′ ⊂ R.

*The inequality.* On the set of (A, B, α, β) with these constraints,
2(A + B) − 2 − 0.09 > ℓ (γ(1, 0) + γ(0, 1)) + (2 − s_u)₊ γ(1, −1) + (2 − s_v)₊ γ(1, 1), with each γ bounded
by the minimum over the six pairs. `checks/g1_certify.c` proves this by branch and bound in
interval arithmetic rounded outward after every operation (`./g1_certify 0.0003 0.09`, about
10 minutes): boxes of
the parameter space are discarded when a constraint fails at all their points, verified when the
lower bound of the left side exceeds the upper bound of the right side plus the margin, and split
otherwise; all boxes are resolved (182 981 408 verified, 32 675 340 discarded; at margin 0,
`./g1_certify 0.001 0` in 16 s, 5 648 098 and 1 061 282). Hence L ≤ Per_γ(R)/2 < 2Λ − 2 − 0.09. ∎

With margin 0.2 the program leaves unresolved boxes, as it should, since the slack of the
finite-dimensional inequality is below 0.2 in places. The bound 0.09 is far from sharp: the
smallest g1 found over norms is 6 − 4√2 ≈ 0.343, at the regular octagon.

Consequences: the hypotheses on g1 in Lemma CT (g1 > 0) and Lemma W (g1 ≥ 0) hold in every norm,
so the close-triple case of the Disk Strategy is non-vacuous for every norm.

## Six to eight points

Status: written 2026-11-28 (the reductions); the finite statements about arc data are checked exactly by
computer (`checks/arc_exact.py`, rational certificates only); overall status written. Formal since 2026-11-30
(`lean/`; Gołąb, Gao and Lau and BCGH Fact 1 are proved there too). Reviewed
independently (Claude Fable 5.2) in two passes: Lemma W2a and Proposition 6 first, then Lemma W3a,
Proposition 7 and both programs, with all runs reproduced; correct, wording fixed. The checker without
sympy (2026-11-29) was reviewed again, with all runs reproduced: sound, wording fixed.

**Lemma W2a (arc form of Lemma W2).** Let p ∈ P. Let d⁺ be the arc length from p to the next point
of P counterclockwise, and let x_1, …, x_m be the points of C⁺ in increasing coordinate. For a set
x_i < … < x_l of window points put w_a(x_i, …, x_l) = min_k max(c(x_k) − c(x_i), c(x_l) − c(x_k))
over i ≤ k ≤ l (0 for a single point), and w⁺ₐ = w_a(x_1, …, x_m) if m ≥ 1. Call side + W2a-served if

- m ≤ 1, or
- d⁺ > Λ, or
- d⁺ + w⁺ₐ ≤ Λ − 2.

Side − likewise, with the clockwise gap d⁻, the points of C⁻ and clockwise arc lengths. If g1 ≥ 0, a
W2a-served side is served in the sense of Lemma W2.

Proof. If m ≤ 1, then w⁺ = 0 and W2 asks η(q − p) + η(q + p) ≤ Λ (definition of Λ) or, with A⁺
empty, 2 ≤ Λ. If d⁺ > Λ, no point has a coordinate in (0, Λ], so A⁺ is empty; the chord walks in w⁺
lie on the arc from x_1 to x_m, which lies in the coordinate interval (Λ, L], so w⁺ < β by Fact M
and 2 + w⁺ < 2 + β ≤ Λ by g1 ≥ 0. If d⁺ ≤ Λ, the next point q has coordinate d⁺ and is the first
element of A⁺; η(q − p) ≤ d⁺ (Fact M), η(q + p) ≤ 2, and for each k the two chord sums in w⁺ are at
most the arc lengths c(x_k) − c(x_1) and c(x_m) − c(x_k) (Fact M), so w⁺ ≤ w⁺ₐ and
η(q − p) + η(q + p) + w⁺ ≤ d⁺ + 2 + w⁺ₐ ≤ Λ. Side − is symmetric. ∎

**Lemma W3a (arc form of Lemma W3 with one point in A).** Let p ∈ P, let A⁺ hold exactly one point
q and C⁺ the points x_1, …, x_m, m ≥ 2. Call side + W3a-served if m = 2 or
d⁺ + w_a(x_2, …, x_m) ≤ Λ − 2. Side − likewise. A W3a-served side is served in the sense of Lemma W3.

Proof. This is Lemma W3 with r = 1 and j = 1. The walker wakes q at time 1 + η(q − p) and x_1 at
T_1 = 1 + η(q − p) + η(x_1 − q) ≤ 1 + η(q − p) + η(q + p) ≤ 1 + Λ: x_1 lies on the counterclockwise
half from q to −q and not after −p, so η(x_1 − q) ≤ η(p + q) by Fact Mon, as in Lemma S. The robot
woken at q serves x_2, …, x_m as in Lemma W2. For m = 2 one point remains and the condition is
η(q − p) + η(q + p) ≤ Λ, the definition of Λ. For m ≥ 3, η(q − p) ≤ d⁺, η(q + p) ≤ 2 and the chord
sums are at most the arc lengths (Fact M), so η(q − p) + η(q + p) + w⁺ ≤ d⁺ + 2 + w_a(x_2, …, x_m) ≤ Λ,
with w⁺ computed for x_2, …, x_m. Side − is symmetric. ∎

Lemma W3 contains Lemma W2 (its case j = 0) and treats the two sides of p with different robots, so if
g1 ≥ 0 and each side of some p is W2a-served or W3a-served, OPT(P) ≤ 1 + Λ. Both notions depend only
on the arc data of P: the cyclic gaps g_0, …, g_{n−1} > 0 between consecutive points (Σ g_k = 2L)
and β (Λ = L − β).

**Proposition 6.** For every norm and every P ⊂ ∂K with |P| = 6, OPT(P) ≤ 1 + Λ. More precisely,
some p ∈ P has both sides W2a-served.

**Proposition 7.** For every norm and every P ⊂ ∂K with |P| = 7 or 8, OPT(P) ≤ 1 + Λ. More
precisely, some p ∈ P has each side W2a-served or W3a-served.

Proof of both. The arc data of P satisfy g_k > 0, 3 ≤ L ≤ 4 (Gołąb), β ≥ 0 (Λ ≤ L),
Λ ≥ 2√2 > 2.8284 (James constant, see "Reduction to the circle") and g1 > 0 (Proposition G). We
claim that for all arc data with g_k > 0, 3 ≤ L ≤ 4, β ≥ 0, Λ ≥ 2.8284 and g1 ≥ 0 some point has
both sides served in the stated sense: by W2a for n = 6, by W2a or W3a for n = 7, 8. The lemmas
above then give OPT(P) ≤ 1 + Λ. Only g1 ≥ 0 is used: in Lemma W2a for an empty A side, and as a
hypothesis of the finite claim, which fails without it already at n = 6 (`arc_exact.py w2a 6 -1 4 4
rotation` finds gaps 536/169, 309/338, 29/338, 478/169, 29/338, 309/338 with β = 198/169, so
g1 = −58/169 < 0). The constant 0.09 of Proposition G is not needed.

The claim is a finite statement about linear inequalities in (g_0, …, g_{n−1}, β). Side + of point i
is not W2a-served iff the next point is within Λ (d⁺ ≤ Λ), C⁺ holds m ≥ 2 points and
d⁺ + w⁺ₐ > Λ − 2. The window half (Λ, L] is an arc, so its points are the a-th to b-th points after i
counterclockwise for some 2 ≤ a < b ≤ n − 1 (a ≥ 2 because the first point after i is in A⁺).
Membership says that the (a − 1)-th point is at distance ≤ Λ, the a-th at distance > Λ, the b-th at
distance ≤ L and, where it exists, the (b + 1)-th at distance > L; each distance is a sum of gaps. With
c = Λ − 2 − d⁺ and the coordinates x_a < … < x_b, the indices k with x_b − x_k > c form an initial
segment and those with x_k − x_a > c a final segment, and w_a(x_a, …, x_b) > c iff the two segments
cover a, …, b (here x_k is the coordinate of the k-th point after i, so x_a, …, x_b are the window
points x_1, …, x_m of the lemmas). So w_a > c iff for some split k₀ ∈ {a − 1, …, b} both x_b − x_{k₀} > c (if k₀ ≥ a)
and x_{k₀+1} − x_a > c (if k₀ < b). Side − is the same with clockwise distances; its window is
(Λ, L), so the two bounds at L become < L and ≥ L, while the bounds at Λ keep their strictness. A
side with one point in A (a = 2) is not W3a-served iff m ≥ 3 and d⁺ + w_a(x_{a+1}, …, x_b) > Λ − 2,
encoded in the same way; this implies that it is not W2a-served either, because dropping the first
point does not increase w_a (for the best split x_k of x_a, …, x_b keep k if k > a, and take a + 1 if
k = a, where max(0, x_b − x_{a+1}) ≤ x_b − x_a). So for each point i the statement "i has a side that is
not served" is a disjunction of finitely many systems of linear inequalities, some strict (per point:
44 systems for W2a at n = 6, 68 for W2a or W3a at n = 7 and 116 at n = 8), and a counterexample to
the claim is a choice of one system for each point whose union, with the hypotheses, has a solution.

`checks/arc_exact.py` decides this (needs numpy and scipy; the commands and outputs are in
`runs/arc/`, made by `runs/arc/run.sh`). Rotating the labels, g_0 may be taken to be a largest gap. A
depth-first search chooses the systems point by point and discards a branch only when its
inequalities have no common solution, proved in rational arithmetic. With t subtracted from every
strict inequality, a branch is impossible iff the maximum of t is ≤ 0. The certificate is a vector
of multipliers y ≥ 0, summing to 1 over the strict inequalities, whose combination bounds t by a
rational number ≤ 0 on the box 0 ≤ g_k ≤ 8, 0 ≤ β ≤ 4, which every branch implies (Σ g_k = 2L ≤ 8,
β = L − Λ < 4). HiGHS proposes y, and the bound is recomputed exactly; a branch whose certificate
fails after rounding is kept, which is always sound. A branch that survives all n points is reported
as a counterexample only with a witness: the HiGHS optimum, rounded to rationals and checked exactly
against every inequality with all strict ones strict. Floating point only proposes certificates and
witnesses. (The sympy simplex is not used: in version 1.13.1 its `lpmax` returned, for one n = 9 leaf
and depending on Python's hash seed, a maximizer that violates the constraints.) Results, all with
g1 ≥ 0:

- n = 6, W2a (`python3 -I checks/arc_exact.py w2a 6 0 4 4 rotation`, about 6 s of CPU): 97 nodes,
  4172 branches discarded, all by rational certificates; no branch survives. The same with g1 ≥ 0.09.
  Without the rotation reduction (`w2a 6 0 4 4 none`): 565 nodes, 24 296 certificates, no survivor.
- n = 7, W2a or W3a (`w3a 7 0 4 4 rotation`, about 10 s of CPU): 264 nodes, 17 689 certificates, no
  survivor.
- n = 8, W2a or W3a (`w3a 8 0 4 4 rotation`, about 2 min of CPU): 1810 nodes, 208 151 certificates,
  no survivor.

(The fifth argument is an upper bound on Λ; Λ ≤ 4 holds anyway.) In these runs no branch was kept
without a certificate and no branch reached the last point, so the results rest on the rational
certificates alone. ∎

For n = 5 the program finds no counterexample either (`w2a 5 0 4 4 rotation`, 20 nodes), a second
proof of Proposition 5 that uses g1 ≥ 0 (Proposition G).

Why W3a is needed at n = 7. Under W2a alone (run with g1 ≥ 9/100) the program stops at n = 7 with arc
data where no point is served (`w2a_n7.txt`): β = 191/200, gaps 2609/1000, 609/1000, 609/1000, 2609/1000, 609/1000, 173/500,
609/1000 (L = 4, Λ = 3.045, g1 = 0.09), slack 173/1000. The independent evaluator
`checks/arc_w2_eval.py` computes W2a and W3a from their definitions in rationals and confirms it
(`w2a_n7_eval.txt`, made by `runs/arc/eval.sh`). Tighter bounds do not help W2a: with g1 ≥ 0.34314
and β ≤ 0.4853, just below and above the values 6 − 4√2 and 6√2 − 8 of the regular octagon, the program
again finds data where W2a serves no point (`w2a_n7_octagon.txt`; slack 0.028). Scaled to the L and β
of the regular octagon, rounded to 10⁻⁹, these data stay W2a-uncovered (`w2a_n7_octagon_values_eval.txt`,
which records the command): every relative coordinate is at least 0.028 from the window boundaries
Λ, L and 2L − Λ, every gap d at least 0.028 from Λ, and every W2a margin at most −0.028, so the
verdicts are the same at the exact values. Any gaps with sum 2L are the arc gaps of a point set on
the unit circle of the regular octagon, so there is a 7-point set on that circle where W2a serves no
point: W2a cannot settle n = 7. In all three data sets every side that W2a leaves unserved has one
point in A and two in the window, so W3a serves it.

By the corollary of `projection.md`, Propositions 6 and 7 hold for every set of 6, 7 or 8 points in
convex position in K.

## Nine points

Status: written 2026-11-29; the finite statement is checked by computer in rational arithmetic
(`checks/chord_exact.py`, rational dual certificates only) and the bounds on β by interval arithmetic
(`checks/beta_certify.c`); overall status written. Formal since 2026-11-30 (`lean/`; Gołąb, Gao and Lau and BCGH Fact 1 are proved there too), including the degenerate sets, by a limit argument. The code of both programs was reviewed independently
(Claude Fable 5.2) in three passes before the final runs, the last one clean.

**Proposition 9.** For every norm and every P ⊂ ∂K with |P| = 9, OPT(P) ≤ 1 + Λ.

The arc forms W2a and W3a do not settle n = 9 (see "What remains"), so the proof keeps the chord
lengths as unknowns, constrained only by inequalities that hold in every norm, and shows by an
exhaustive search that they cannot be chosen so that Lemma W4 fails at every point. Two more
ingredients are needed: a bound on how far a point of ∂K can be off a chord, and bounds on β that
depend on Λ.

**Lemma FM (flat midpoint).** Let u, r ∈ ∂K and let q lie on an arc of ∂K from u to r of η-length at
most L. Then η(q − u) + η(r − q) − η(r − u) ≤ 2(2 − η(u + r)).

Proof. If the arc has length L, then r = −u (Fact H), the right side is 4 and the left side is at most
2 + 2 − 2. Otherwise u ≠ −r and the arc lies in the cone spanned by u and r, so the ray from 0 through q
meets the segment [u, r] at x = (1 − λ)u + λr with λ ∈ [0, 1], x ≠ 0, η(x) ≤ 1 and q = x/η(x). The
function φ(λ) = η((1 − λ)u + λr) is convex with φ(0) = φ(1) = 1 and φ(1/2) = η(u + r)/2. For λ ≤ 1/2
write 1/2 = μλ + (1 − μ)·1 with μ = 1/(2(1 − λ)) ∈ [1/2, 1]; then φ(1/2) ≤ μφ(λ) + 1 − μ, so
1 − φ(λ) ≤ (1 − φ(1/2))/μ ≤ 2 − η(u + r), and symmetrically for λ ≥ 1/2. Since q − x = (1/η(x) − 1)x
has norm 1 − η(x), η(q − u) ≤ 1 − η(x) + η(x − u) and η(r − q) ≤ 1 − η(x) + η(r − x), and
η(x − u) + η(r − x) = η(r − u) because x ∈ [u, r]. Adding, the left side is at most
2(1 − η(x)) ≤ 2(2 − η(u + r)). ∎

If u and r lie on one flat piece of ∂K (η(u + r) = 2), the proof gives η(x) = 1, so q = x ∈ [u, r].
In earlier floating-point computations on whole combinatorial types (mixed-integer programs, scripts
not kept), one type of the relaxation stayed open at Λ = 2√2 for β > 0.62 without Lemma FM and closed
for β ≤ 0.733 with it.

**Lemma B (β by bins of Λ).** For each row (Λ_lo, Λ_hi, b) of the table below, every norm with
Λ ∈ [Λ_lo, Λ_hi] has β < b.

Proof. In the notation of Proposition G, A + B = Λ and L ≤ Per_γ(R)/2, so it suffices that
Λ + b > Per_γ(R)/2 on the parameter set of Proposition G restricted to A + B ∈ [Λ_lo, Λ_hi].
`checks/beta_certify.c` proves this with the branch and bound and the outward rounding of
`checks/g1_certify.c` (A, B ∈ [0.82, 2] initially, since A, B ≤ 2 and A + B ≥ 2√2), bounding the left side
below by max(A_lo + B_lo, Λ_lo) + b on each box; the decimal edges are padded by 10⁻⁹, far more than
their conversion error, so the certified range contains the bin. In every row all boxes are resolved
(`./beta_certify w Λ_lo Λ_hi b` with minimum box width w = 0.0005 for Λ_lo < 3 and 0.001 otherwise;
outputs `runs/n9/beta_cert_*.txt`, made by `runs/n9/run_beta.sh`). ∎

**The relaxation.** Label P = {p_0, …, p_8} counterclockwise, let g_k > 0 be the arc gap from p_k to
p_{k+1} (indices mod 9, Σ g_k = 2L) and rotate the labels so that g_0 is a largest gap. The unknowns
are g_0, …, g_8, β (Λ = L − β) and, for i < j, c_ij = η(p_j − p_i) and e_ij = η(p_i + p_j). Every
distance between two of the 18 points ±p_i is then some c_ij, e_ij or η(2p_i) = 2. The following
inequalities hold at the true values, in every norm:

- (R1) 3 ≤ L ≤ 4 (Gołąb); Λ_lo ≤ Λ ≤ Λ_hi and 0 ≤ β ≤ b for a row of the table (Lemma B);
  g1 ≥ 9/100 (Proposition G); g_0 ≥ g_k; every distance in [0, 2].
- (R2) c_ij is at most each of the two arcs between p_i and p_j (Fact M), and c_ij + e_ij ≤ Λ (the
  definition of Λ with the vectors p_j and p_i).
- (R3) the triangle inequality for every three of the 18 points.
- (R4) for four points a, b, c, d of ∂K in counterclockwise order,
  η(c − a) + η(d − b) ≥ η(b − a) + η(d − c) and ≥ η(c − b) + η(d − a): the diagonals [a, c] and [b, d]
  meet at a point o, and η(b − a) + η(d − c) ≤ η(o − a) + η(b − o) + η(o − c) + η(d − o); the other pair
  likewise. Used for every four points of P.
- (R5) if p_j is at counterclockwise offset o from p_i, then e_ij = η(p_j − (−p_i)) ≤ |L − o| (Fact M:
  −p_i is at offset L).
- (R6) for one of the 18 points u and points v_1, …, v_s of ±P in this order on a half from u (the last
  may be −u): η(v_{l+1} − u) ≥ η(v_l − u) (Fact Mon), and for a < b,
  η(v_a − u) + η(v_b − v_a) + 2η(u + v_b) ≤ 4 + η(v_b − u) (Lemma FM).

(R1) to (R4) are linear in the unknowns as they stand. (R5) and (R6) need to know which offsets are
below L and the order along halves; the search adds them once its choices fix these.

**Unserved sides.** Call P nondegenerate if no offset between two of its points equals Λ, L or 2L − Λ.
For a point p_i of a nondegenerate P and side +, A⁺ is the set of the first r points after p_i, those
at offset in (0, Λ), and the window C⁺ the next m points, at offset in (Λ, L); side − likewise
clockwise. A side with m ≤ 1 is served in the sense of Lemma W4 (j = 0 with the bound of Lemma S, or the
free robot within 1 + 2). Write K = 1 + Λ, x_1, …, x_m for the window points and a_1, …, a_r for the
points of A⁺ in order, t_l for the times of Lemma W4 and T_j for those of Lemma W3, D⁺_k = Σ_{k≤l<m} η(x_{l+1} − x_l) and
D⁻_{j,k} = Σ_{j<l<k} η(x_{l+1} − x_l). If side + has m ≥ 2 and is not served in the sense of Lemma W4,
then:

- if r ≥ 1, there is J ∈ {1, …, m} with T_J > K such that for every j ∈ {0, …, J − 1} there is
  k₀ ∈ {j, …, m} with t_l + η(x_k − a_l) + D⁺_k > K for every k ∈ {j + 1, …, k₀} and
  t_l + η(x_k − a_l) + D⁻_{j,k} > K for every k ∈ {k₀ + 1, …, m}, for every l ≤ r;
- if r = 0, then T_m > K and the same holds for j = 0 with the free robot, 1 + η(x_k − p_i) in place of
  t_l + η(x_k − a_l).

Proof. If r ≥ 1, take j = m in Lemma W4: the server condition is void, so T_m > K; let J be the least j ≥ 1
with T_j > K. For j < J the walker condition holds, so the server condition fails: for every split
k ∈ {j + 1, …, m}, t_1 + η(x_k − a_1) + max(D⁻_{j,k}, D⁺_k) > K. The quantity
t_1 + η(x_k − a_1) + D⁻_{j,k} does not decrease with k: D⁻ gains a chord, and η(x_k − a_1) does not
decrease by Fact Mon, since x_{j+1}, …, x_m lie in this order on the half from a_1 to −a_1 (their
offsets from p_i are in (Λ, L), that of a_1 in (0, Λ)). So the splits where it exceeds K form a final
segment {k₀ + 1, …, m}, and at the other splits the forward walk is late. For l ≥ 2,
t_1 + η(x_k − a_1) ≤ t_l + η(x_k − a_l) by the triangle inequality, so the robot woken at a_l is late
too. If r = 0, Lemma W4 allows j = 0 and j = m, and both fail; the argument is the same with the free
robot, using Fact Mon on the half from p_i. ∎

In a nondegenerate P with OPT(P) > 1 + Λ every point has an unserved side (Lemma W4), so the
inequalities above hold at the true values for one side of every point, all strict ones strictly.

*Degenerate sets.* OPT(P) is continuous in the points (a minimum over finitely many wake-up trees of
makespans that are maxima of sums of distances), and the nondegenerate sets are dense: in arc coordinates the
degenerate ones lie on finitely many hyperplanes. So if OPT(P) > 1 + Λ for some 9-point P, the same
holds for a nondegenerate set near it, and it suffices to exclude nondegenerate counterexamples.

**The search.** `checks/chord_exact.py` does a depth-first search over the points p_0, …, p_8. For each
point it chooses a side and (r, m) with m ≥ 2, which adds the strict offset inequalities that define
A and C, (R5) for all j, and (R6) for u = p_i with the points of A and C and for u = a_l with the
later points of A, the window and −p_i (all of them lie on the half from a_l); then J; then a k₀ for
each j < J. After every choice it considers the LP that maximizes t, subtracted from every strict
inequality (in exact mode it solves only the dual in floating point, to propose multipliers), and
discards the branch only when a rational dual certificate bounds t by a number ≤ 0 on
the box 0 ≤ g_k ≤ 8, 0 ≤ β ≤ 4, distances in [0, 2], as in `checks/arc_exact.py`; a branch whose
certificate fails after rounding is kept. At a leaf every point has chosen a side, which fixes for every
pair whether the offset from p_i to p_j is below L, hence the cyclic order of the 18 points ±p_i: −p_i
lies in the gap after the last point at offset below L from p_i (after p_i itself if there is none); antipodes in one gap keep the
counterclockwise order of their originals, since x ↦ −x preserves orientation, and these originals are
the points of P in the antipodal arc, hence consecutive; a gap longer than L holds all nine antipodes,
starting with −p_{a+1} if it is the gap after p_a. The
level-2 system adds (R4) for every four of the 18 points in this order and (R6) on both halves of each
of them, and a leaf counts as closed only when a rational certificate shows that this system has t ≤ 0;
otherwise it is reported as open. A nondegenerate counterexample satisfies every system on its path
with t > 0, so its branch is never discarded and its leaf is never closed. (The program checks at each
leaf that the derived order agrees with an interior float solution when there is one. It also demands
lateness from every robot of A, not only from a_1, which the proof above allows. Its docstring calls
Lemma FM "Lemma F".)

The 56 side structures of p_0 are independent tasks. Results, `python3 -I checks/chord_exact.py 9 9/100
b Λ_lo Λ_hi exact 20 <workers>` for each row (outputs in `runs/n9/`; `runs/n9/run.sh` repeats all of
them on one machine). The saved runs were split by task over two machines (environment variable
`TASKS`, part files `_partK`; Python 3.12 with scipy 1.13.1 and 1.18.1), and nine tasks were computed on
both, with identical statistics. Some part files end without a `done` line: in [2.84, 2.86] and [2.86, 2.88]
runs were stopped to move their remaining tasks to the other machine or because those tasks were
finished there, and the first parts of the four bins above 3.2 ended in an out-of-memory error after 9
or 10 tasks. A task line is printed only after its task has
returned, so the task lines of these files are complete results, and the other tasks are in the other
parts. `checks/check_bins.py` checks that the files of each bin report every task 0, …, 55 with the right
parameters and no open leaf, and lists the files without a `done` line:

| Λ bin | b | LPs | leaves closed at level 2 |
|---|---|---|---|
| [2.8284, 2.84] | 0.747 | 1 317 288 | 16 |
| [2.84, 2.86] | 0.733 | 1 311 756 | 16 |
| [2.86, 2.88] | 0.708 | 747 732 | 0 |
| [2.88, 2.9] | 0.683 | 684 979 | 0 |
| [2.9, 2.95] | 0.658 | 628 792 | 0 |
| [2.95, 3] | 0.601 | 456 673 | 0 |
| [3, 3.1] | 0.55 | 404 552 | 0 |
| [3.1, 3.2] | 0.44 | 320 411 | 0 |
| [3.2, 3.4] | 0.35 | 320 411 | 0 |
| [3.4, 3.6] | 0.20 | 320 171 | 0 |
| [3.6, 3.8] | 0.095 | 320 163 | 0 |
| [3.8, 4] | 0.035 | 320 163 | 0 |

LPs are counted once per task (7 153 091 in all); no leaf is open in any bin, so every leaf that the
search reached was closed at level 2, and no branch was kept without a certificate.

The bins cover
[2.8284, 4] ⊃ [2√2, 4], and every norm has Λ in this range (James constant; Λ ≤ L ≤ 4). Hence no
nondegenerate 9-point set violates the bound, and by continuity no 9-point set does. ∎

By the corollary of `projection.md`, Proposition 9 holds for every set of 9 points in convex position
in K.

## What remains for the boundary form

Case II: the hypothesis of Lemma CT fails at every p. In particular no p has both arc gaps
≤ g1, so for n ≥ 3 points the cyclic gaps contain no two consecutive gaps both ≤ g1, so at least ⌈n/2⌉
gaps exceed g1, hence ⌈n/2⌉ g1 < 2L and n < 4L/g1: n ≤ 38 for the regular octagon
(4L/g1 ≈ 38.6) and n ≤ 24 for l2 (≈ 24.4). For comparison, in BGHO24's second case for l2
all central gaps exceed π/11, hence there are at most 21 points.

Open parts, as of 2026-11-30 (the boundary form holds for |P| ≤ 9, formal in `lean/` with no hypotheses; in text for |P| ≤ 4 by BCGH, Theorem 3, for |P| = 5 by Proposition 5, for |P| = 6, 7, 8
by Propositions 6 and 7 and for |P| = 9 by Proposition 9):

- Claim W4 (Hard core, final form, above): numerical evidence only, with W4 margins of +0.088 or
  more in the searches.
- g1 > 0 is proved (Proposition G). A different route, the averaged inequality 2C ≥ (L + 2)/2 for
  the mean chord C of a quarter of the circle (equality for parallelograms; it would also give
  Λ ≥ (L + 2)/2), remains numerical (`checks/g1_check.c`).
- Ten points and more. Why Proposition 9 needs chords: the arc forms W2a and W3a do not settle n = 9,
  whatever bound on β is proved. With Λ ≤ 2.8285 and β ≤ 0.4853 (`w3a 9 0 4853/10000 28285/10000 rotation`,
  `w3a_n9_octagon.txt`) the program finds arc data, checked in rationals, where no point is served:
  β = 33/68, gaps 238/99, 217/488, 31/763, 40/99, 217/488, 2, 217/488, 40/99, 31/763 (L = 3.31370,
  Λ = 2.82840), smallest strict slack 0.0203. Scaled to the L and β of the regular octagon and rounded
  to 10⁻⁹, they stay uncovered (`w3a_n9_octagon_values_eval.txt`: every relative coordinate is at least
  0.0202 from the window boundaries, every gap d at least 0.0202 from Λ, and every margin of an
  unserved side at most −0.0202), so, as for W2a at n = 7, there is a 9-point set on the unit circle
  of the regular octagon where neither W2a nor W3a serves a point. On that circle, for each of 400
  rotations spread over one eighth of the circle and for the reflected set (numerical,
  `runs/arc/octagon_n9_true.py`, output `w3a_n9_octagon_true.txt`), the same schedules as W2a and W3a
  with chords in place of arcs serve some point, with set margin at least +0.006 (at most +0.20), and
  the true margins of Lemmas W3 and W4, where the walker may take any number of window points
  (`checks/true_margin.c`, `eval` mode, norm `poly:4`), are at least +0.38. So for this set and this
  norm the loss is in the estimates η(q − p) ≤ d, η(q + p) ≤ 2 and chord ≤ arc, each sharp only when
  the points involved lie on one edge of the unit circle, while the set needs many such pairs at once;
  the margin left by those schedules is small, and the richer walker of W3 adds much more. Two sets
  with larger β are kept in `runs/arc/eval.sh`: β = 4117/5000 with gaps 7843/10000, 1039/2500,
  167/1250, 23829/10000, 2031/2500, 79/10000, 2157/5000, 8047/10000, 8649/5000 (L = 3.7513,
  Λ = 2.9279; violations at least 0.28, `w3a_n9_eval.txt`), and, found by the reviewer, β = 537990/10⁶
  with gaps 510956, 1816601, 504557, 526841, 13501, 514479, 2300688, 13564, 531651 (in units of 10⁻⁶;
  L = 3.366419, Λ = 2.828429; violations at least 0.20, `w3a_n9_beta054_eval.txt`). Letting the walker
  of a longer A side also take window points (Lemma W3 with r ≥ 2, chord walks bounded by arcs) still
  left such data at n = 9, 10 and 12 under the proved bounds (floating-point searches, scripts not
  kept). For n ≥ 9 one needs estimates that use the norm beyond its arc data. Proposition 9 does this
  with chords as unknowns, Lemma FM and the bins of Lemma B; the same search for n ≥ 10 has not been
  run.
- Sets not in convex position: `projection.md` reduces sets in convex position to boundary sets,
  and the other sets are not covered by these notes.
