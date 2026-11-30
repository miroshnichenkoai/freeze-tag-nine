"""Exact check of the arc statements behind proofs/disk_strategy.md ("Six to eight points").

Arc data: a circle of length 2L with n points, gaps g_0..g_{n-1} > 0 (sum 2L) between consecutive points,
Lambda = L - beta, g1 = L - 2 beta - 2, with 3 <= L <= 4, 0 <= beta <= BETA_HIGH, 2.8284 <= Lambda <= LAM_HIGH
(2.8284 < 2 sqrt 2) and g1 >= G1_LOW. Point k has coordinate g_0 + ... + g_{k-1}. For point i, side + has the
gap d = g_i, the window half C+ (counterclockwise distances in (Lambda, L]) and A+ (distances in (0, Lambda]);
side - has d = g_{i-1}, C- (clockwise distances in (Lambda, L)) and A- (clockwise distances in (0, Lambda]).
With w(S) = min_k max(x_k - x_first, x_last - x_k) over the sorted coordinates of a set S of window points,
a side is served
  rule w2a (Lemma W2a): if |C| <= 1, or d > Lambda (A empty), or d + w(C) <= Lambda - 2;
  rule w3a (Lemmas W2a and W3a): as w2a, or if |A| = 1 and (|C| = 2, or d + w(C minus its first point)
  <= Lambda - 2).
The statement: some point has both sides served.

A counterexample needs a bad side at every point. A bad side is a side, the positions a < b of its window
points among the points after i in that direction (a >= 2, since A is nonempty), and the failure of the
split-walk condition: w(S) > c with c = Lambda - 2 - d holds iff for some split k0 the points of S up to k0
are far from the last one and those after k0 far from the first one. Depth-first search over these choices,
point by point; with the rotation reduction g_0 is a largest gap. A branch is the system of its inequalities
in (g_0..g_{n-1}, beta); it is impossible iff max t <= 0, where t is subtracted from every strict inequality.
A branch is pruned only with a dual certificate: multipliers y >= 0 on the inequalities, with sum 1 over the
strict ones, found by HiGHS and checked in rationals, whose combination bounds t by a value <= 0 on the box
0 <= g_k <= 8, 0 <= beta <= 4 (implied by L <= 4 and Lambda >= 2.8284). A branch whose float optimum is
<= 1e-7 but whose certificate fails after rounding is kept, which is always sound. A leaf (all n points bad)
is a counterexample only with a witness: the HiGHS optimum of t, rounded to rationals and checked exactly
against every inequality with t > 0; it is printed and the program exits with 1. A leaf with neither a
witness nor a certificate is reported as unresolved and the program exits with 2; a wrong command line
prints this text and exits with 3. Floating point only
proposes certificates and witnesses. Needs numpy and scipy (HiGHS).
Usage: python3 -I checks/arc_exact.py <rule w2a|w3a> <n> <G1_LOW> <BETA_HIGH> <LAM_HIGH> <symmetry rotation|none>
  w2a 6 0 4 4 rotation        Proposition 6 (also with G1_LOW = 9/100)
  w2a 7 9/100 4 4 rotation    fails; also w2a 7 34314/100000 4853/10000 4 rotation (octagon values 6 - 4 sqrt 2,
                              6 sqrt 2 - 8 rounded outward)
  w3a 7 0 4 4 rotation, w3a 8 0 4 4 rotation    Proposition 7
  w3a 9 0 4853/10000 28285/10000 rotation      fails: arc data close to the L and Lambda of the regular octagon
                                               (see runs/arc/w3a_n9_octagon_values_eval.txt)
"""
import sys
from fractions import Fraction as Fr

import numpy as np
from scipy.optimize import linprog

if len(sys.argv) != 7:
    print(__doc__)
    sys.exit(3)
RULE = sys.argv[1]
N = int(sys.argv[2])
G1_LOW = Fr(sys.argv[3])
BETA_HIGH = Fr(sys.argv[4])
LAM_HIGH = Fr(sys.argv[5])
SYMMETRY = sys.argv[6]
if RULE not in ("w2a", "w3a") or SYMMETRY not in ("rotation", "none"):
    print(__doc__)
    sys.exit(3)
LAM_LOW = Fr(28284, 10000)
# a linear form is (coefficients over (g_0..g_{n-1}, beta), constant);
# a constraint is (coefficients, constant, strict): sum coef*x + const >= 0 (> 0 if strict)


def lin(gcoef: dict, beta: Fr, const: Fr) -> tuple[list[Fr], Fr]:
    c = [Fr(0)] * (N + 1)
    for k, v in gcoef.items():
        c[k % N] += v
    c[N] += beta
    return c, const


def const_form(v: Fr) -> tuple[list[Fr], Fr]:
    return [Fr(0)] * (N + 1), v


def add(a: tuple[list[Fr], Fr], b: tuple[list[Fr], Fr], s: Fr) -> tuple[list[Fr], Fr]:
    """a + s*b."""
    return [x + s * y for x, y in zip(a[0], b[0])], a[1] + s * b[1]


def ccw(i: int, o: int) -> tuple[list[Fr], Fr]:
    """Counterclockwise arc distance from point i to the o-th point after it."""
    return lin({i + k: Fr(1) for k in range(o)}, Fr(0), Fr(0))


def cw(i: int, o: int) -> tuple[list[Fr], Fr]:
    """Clockwise arc distance from point i to the o-th point before it."""
    return lin({i - k: Fr(1) for k in range(1, o + 1)}, Fr(0), Fr(0))


L_FORM = lin({k: Fr(1, 2) for k in range(N)}, Fr(0), Fr(0))
BETA_FORM = lin({}, Fr(1), Fr(0))
LAM = add(L_FORM, BETA_FORM, Fr(-1))                 # L - beta
LAMm2 = add(LAM, const_form(Fr(2)), Fr(-1))          # Lambda - 2
G1 = add(LAMm2, BETA_FORM, Fr(-1))                   # L - 2 beta - 2


def ge(a, b, strict: bool):
    """a >= b (or a > b) as a constraint on a - b."""
    d = add(a, b, Fr(-1))
    return (d[0], d[1], strict)


def base_constraints() -> list:
    cons = [ge(lin({k: Fr(1)}, Fr(0), Fr(0)), const_form(Fr(0)), True) for k in range(N)]
    cons.append(ge(L_FORM, const_form(Fr(3)), False))
    cons.append(ge(const_form(Fr(4)), L_FORM, False))
    cons.append(ge(BETA_FORM, const_form(Fr(0)), False))
    cons.append(ge(const_form(BETA_HIGH), BETA_FORM, False))
    cons.append(ge(LAM, const_form(LAM_LOW), False))
    cons.append(ge(const_form(LAM_HIGH), LAM, False))
    cons.append(ge(G1, const_form(G1_LOW), False))
    if SYMMETRY == "rotation":   # relabel by a rotation so that g_0 is a largest gap
        for k in range(1, N):
            cons.append(ge(lin({0: Fr(1)}, Fr(0), Fr(0)), lin({k: Fr(1)}, Fr(0), Fr(0)), False))
    return cons


def window_systems(i: int) -> list[tuple]:
    """(dist, d, a, b, constraints): side of point i with A nonempty and window points a..b, b > a."""
    out = []
    for side in (0, 1):
        dist = ccw if side == 0 else cw
        d = lin({i: Fr(1)}, Fr(0), Fr(0)) if side == 0 else lin({i - 1: Fr(1)}, Fr(0), Fr(0))
        for a in range(2, N):
            for b in range(a + 1, N):
                cons = [ge(LAM, dist(i, a - 1), False), ge(dist(i, a), LAM, True)]   # a-1 in A, a beyond Lambda
                if side == 0:   # (Lambda, L]
                    cons.append(ge(L_FORM, dist(i, b), False))
                    if b <= N - 2:
                        cons.append(ge(dist(i, b + 1), L_FORM, True))
                else:           # (Lambda, L) clockwise
                    cons.append(ge(L_FORM, dist(i, b), True))
                    if b <= N - 2:
                        cons.append(ge(dist(i, b + 1), L_FORM, False))
                out.append((dist, d, a, b, cons))
    return out


def long_split_walk(dist, i: int, d, lo: int, b: int) -> list[list]:
    """Systems for w(points lo..b) > Lambda - 2 - d, one per split k0 in lo-1..b."""
    c = add(LAMm2, d, Fr(-1))
    out = []
    for k0 in range(lo - 1, b + 1):
        extra = []
        if k0 >= lo:      # x_b - x_{k0} > c
            extra.append(ge(add(dist(i, b), dist(i, k0), Fr(-1)), c, True))
        if k0 + 1 <= b:   # x_{k0+1} - x_lo > c
            extra.append(ge(add(dist(i, k0 + 1), dist(i, lo), Fr(-1)), c, True))
        out.append(extra)
    return out


def bad_sides_w2a(i: int) -> list[list]:
    out = []
    for dist, d, a, b, cons in window_systems(i):
        out += [cons + extra for extra in long_split_walk(dist, i, d, a, b)]
    return out


def bad_sides_w3a(i: int) -> list[list]:
    """As w2a; with one point in A (a = 2) the side is bad iff |C| >= 3 and the walk from the second window point
    is long (that failure implies the w2a failure, since dropping the first point does not lengthen w)."""
    out = []
    for dist, d, a, b, cons in window_systems(i):
        if a == 2 and b == 3:
            continue
        lo = a + 1 if a == 2 else a
        out += [cons + extra for extra in long_split_walk(dist, i, d, lo, b)]
    return out


UB = [Fr(8)] * N + [Fr(4)]   # 2L <= 8 bounds every gap, beta = L - Lambda < 4


def dual_bound(cons: list, y: list[Fr]) -> Fr | None:
    """Upper bound on t from multipliers y >= 0 (normalized to sum 1 over strict inequalities)."""
    s = sum(yj for yj, (_, _, strict) in zip(y, cons) if strict)
    if s <= 0:
        return None
    y = [yj / s for yj in y]
    val = sum(yj * const for yj, (_, const, _) in zip(y, cons))
    for k in range(N + 1):
        r = sum(yj * coef[k] for yj, (coef, _, _) in zip(y, cons))
        if r > 0:
            val += r * UB[k]
    return val


def float_dual(cons: list) -> tuple[float, list[float]]:
    """HiGHS on the dual: min sum y c + sum UB r, r >= A^T y, y >= 0, sum_strict y = 1."""
    m = len(cons)
    cost = [float(c) for _, c, _ in cons] + [float(u) for u in UB]
    A_ub = np.zeros((N + 1, m + N + 1))
    for j, (coef, _, _) in enumerate(cons):
        for k in range(N + 1):
            A_ub[k, j] = float(coef[k])
    for k in range(N + 1):
        A_ub[k, m + k] = -1.0
    A_eq = np.array([[1.0 if s else 0.0 for _, _, s in cons] + [0.0] * (N + 1)])
    bounds = [(0, 1e4)] * m + [(0, None)] * (N + 1)
    res = linprog(c=cost, A_ub=A_ub, b_ub=np.zeros(N + 1), A_eq=A_eq, b_eq=[1.0], bounds=bounds, method="highs")
    if res.status != 0:
        raise RuntimeError(f"dual linprog status {res.status}: {res.message}")
    return res.fun, list(res.x[:m])


def certified_nonpositive(cons: list, y_float: list[float]) -> bool:
    for lim in (None, 10**3, 10**6, 10**9):
        y = [Fr(max(v, 0.0)) if lim is None else Fr(max(v, 0.0)).limit_denominator(lim) for v in y_float]
        b = dual_bound(cons, y)
        if b is not None and b <= 0:
            return True
    return False


def primal_witness(cons: list) -> tuple[Fr, list[Fr], Fr] | None:
    """A point where every inequality holds and the smallest strict slack t is > 0, checked in rationals.

    HiGHS maximizes t (subtracted from every strict inequality, t <= 1) over the box; the optimum is rounded
    to rationals with several denominator limits and checked exactly. Returns (t, gaps, beta) or None."""
    m = len(cons)
    A_ub = np.zeros((m, N + 2))
    b_ub = np.zeros(m)
    for j, (coef, const, strict) in enumerate(cons):   # coef.x + const - t*strict >= 0
        A_ub[j, :N + 1] = [-float(c) for c in coef]
        A_ub[j, N + 1] = 1.0 if strict else 0.0
        b_ub[j] = float(const)
    cost = [0.0] * (N + 1) + [-1.0]
    bounds = [(0, float(u)) for u in UB] + [(None, 1.0)]
    res = linprog(c=cost, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    if res.status != 0 or -res.fun <= 0:
        return None
    for lim in (10**3, 10**4, 10**6, 10**9, None):
        x = [Fr(v) if lim is None else Fr(v).limit_denominator(lim) for v in res.x[:N + 1]]
        slacks = [(sum(c * xi for c, xi in zip(coef, x)) + const, strict) for coef, const, strict in cons]
        if all(v >= 0 for v, _ in slacks) and all(v > 0 for v, strict in slacks if strict):
            return min(v for v, strict in slacks if strict), x[:N], x[N]
    return None


def main() -> None:
    base = base_constraints()
    bad_sides = bad_sides_w2a if RULE == "w2a" else bad_sides_w3a
    options = [bad_sides(i) for i in range(N)]
    stats = {"nodes": 0, "pruned_cert": 0, "kept_uncertified": 0, "leaves": 0}
    print(f"rule {RULE}, n {N}, g1 >= {G1_LOW}, beta <= {BETA_HIGH}, Lambda <= {LAM_HIGH}, symmetry {SYMMETRY}, "
          f"{len(options[0])} bad-side systems per point")

    def dfs(i: int, cons: list) -> None:
        stats["nodes"] += 1
        if stats["nodes"] % 2000 == 0:
            print("progress", stats, file=sys.stderr, flush=True)
        if i == N:
            stats["leaves"] += 1
            w = primal_witness(cons)
            if w is not None:
                print(f"counterexample, checked in rationals, smallest strict slack {w[0]}: gaps {[str(g) for g in w[1]]}, "
                      f"beta {w[2]}")
                sys.exit(1)
            val, y = float_dual(cons)
            if val <= 1e-7 and certified_nonpositive(cons, y):
                stats["pruned_cert"] += 1
                return
            print(f"unresolved leaf (no witness, no certificate), float max t {val}; stats {stats}")
            sys.exit(2)
        for opt in options[i]:
            new = cons + opt
            val, y = float_dual(new)
            if val <= 1e-7:
                if certified_nonpositive(new, y):
                    stats["pruned_cert"] += 1
                    continue
                stats["kept_uncertified"] += 1
            dfs(i + 1, new)

    dfs(0, base)
    print(f"nodes {stats['nodes']}, pruned by a rational dual certificate {stats['pruned_cert']}, "
          f"kept without a certificate {stats['kept_uncertified']}, leaves {stats['leaves']}, counterexamples 0")


if __name__ == "__main__":
    main()
