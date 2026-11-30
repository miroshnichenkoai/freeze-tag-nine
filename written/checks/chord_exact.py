"""Chord check of Claim W4 for n points: depth-first search with distances as LP unknowns.

Unknowns: gaps g_0..g_{n-1} (sum 2L), beta (Lambda = L - beta), and the distances between the 2n points +-p_i:
c_ij = eta(p_j - p_i), e_ij = eta(p_i + p_j) (i < j; e_ii = 2). Base constraints (valid in every norm): gaps > 0,
3 <= L <= 4, LAM_LO <= Lambda <= LAM_HI, 0 <= beta <= B_HIGH, g1 >= G1_LOW, g_0 a largest gap (rotation),
0 <= distance <= 2, c_ij <= both arcs between p_i and p_j (Fact M), c_ij + e_ij <= Lambda (definition of Lambda),
the triangle inequalities among the 2n points, and the quadrilateral inequalities for four points of P in cyclic order.
A counterexample needs a bad side at every point. A bad side of point i: a side, r = |A|, m = |C| >= 2 (m <= 1 is
served by Lemma S or the free robot), and a failure pattern of Lemma W4 with any number j of window points for the
walker: the smallest J >= 1 with the walker late at J, and for every jw < J a split k0 such that the server is late at
every remaining window point (by the walk back for k > k0, forward for k <= k0; exhaustive because the walk back plus
the arrival is nondecreasing along the window, Fact Mon). Choosing the side fixes which other points lie within L of
p_i, which adds the arc bounds e_ij <= |L - o_ij| and the Mon and flat-midpoint chains on that half.
Flat midpoint (Lemma F): for q on the arc from u to r within a half, eta(q - u) + eta(r - q) - eta(r - u)
<= 2 (2 - eta(u + r)).
Degenerate sets (some arc offset between two points equal to Lambda, L or 2L - Lambda) are excluded: every structure
inequality is strict. That suffices: OPT(P) is continuous in the points (a minimum over finitely many wake-up trees
of continuous makespans) and the nondegenerate sets are dense, so OPT <= 1 + Lambda on them extends to all sets.
Search: decisions point by point (side and structure, then J, then each split), an LP after every decision;
max t over the branch, t subtracted from every strict inequality. MODE float: prune when the float optimum is
<= 1e-7. MODE exact: prune only with a rational dual certificate (as checks/arc_exact.py), keep otherwise. A leaf
is closed only the same way, on the level-2 system (the cyclic order of the 2n points derived combinatorially from
the chosen sides, checked against an interior float point when there is one); otherwise it is reported as open and
the search continues. The bound is a proof only if every task reports leaves_open 0 in exact mode.
The structures of the first point are tasks for a pool of WORKERS processes; one line per finished task.
Usage: python3 chord_exact.py <n> <G1_LOW> <B_HIGH> <LAM_LO> <LAM_HI> <MODE float|exact> <max_leaves_reported> <WORKERS>
"""
import ast
import itertools
import os
import sys
from fractions import Fraction as Fr
from multiprocessing import Pool

import numpy as np
from scipy.optimize import linprog

if len(sys.argv) != 9:
    print(__doc__)
    sys.exit(3)
N = int(sys.argv[1])
G1_LOW, B_HIGH, LAM_LO, LAM_HI = (Fr(x) for x in sys.argv[2:6])
MODE = sys.argv[6]
MAX_LEAVES = int(sys.argv[7])
WORKERS = int(sys.argv[8])
if MODE not in ("float", "exact"):
    print(__doc__)
    sys.exit(3)

# variable layout
GV = list(range(N))
BV = N
CV = {}
EV = {}
_k = N + 1
for _i in range(N):
    for _j in range(_i + 1, N):
        CV[(_i, _j)] = _k
        _k += 1
        EV[(_i, _j)] = _k
        _k += 1
NV = _k
UB = [Fr(8)] * N + [Fr(4)] + [Fr(2)] * (NV - N - 1)

Form = tuple  # (dict var -> Fr, Fr const)


def F(coef: dict, const: Fr) -> Form:
    return dict(coef), Fr(const)


def add(a: Form, b: Form, s: Fr) -> Form:
    out = dict(a[0])
    for k, v in b[0].items():
        out[k] = out.get(k, Fr(0)) + s * v
    return {k: v for k, v in out.items() if v != 0}, a[1] + s * b[1]


def ge(a: Form, b: Form, strict: bool) -> tuple:
    """a >= b (> if strict) as (coef, const, strict) with coef.x + const >= 0."""
    d = add(a, b, Fr(-1))
    return d[0], d[1], strict


ZERO = F({}, Fr(0))
L_F = F({g: Fr(1, 2) for g in GV}, Fr(0))
B_F = F({BV: Fr(1)}, Fr(0))
LAM_F = add(L_F, B_F, Fr(-1))
K_F = add(F({}, Fr(1)), LAM_F, Fr(1))   # 1 + Lambda


def const(v) -> Form:
    return F({}, Fr(v))


def ccw(i: int, k: int) -> Form:
    """ccw arc from p_i to the k-th point after it."""
    return F({(i + q) % N: Fr(1) for q in range(k)}, Fr(0))


def D(a: int, b: int) -> Form:
    """Distance between points a, b of the 2n points (index >= N: antipode of index - N)."""
    if a == b:
        return ZERO
    ia, na = a % N, a >= N
    ib, nb = b % N, b >= N
    if na == nb:
        return F({CV[(min(ia, ib), max(ia, ib))]: Fr(1)}, Fr(0))
    if ia == ib:
        return const(2)
    return F({EV[(min(ia, ib), max(ia, ib))]: Fr(1)}, Fr(0))


def base_constraints() -> list:
    cons = [ge(F({g: Fr(1)}, Fr(0)), ZERO, True) for g in GV]
    cons += [ge(L_F, const(3), False), ge(const(4), L_F, False), ge(B_F, ZERO, False), ge(const(B_HIGH), B_F, False),
             ge(LAM_F, const(LAM_LO), False), ge(const(LAM_HI), LAM_F, False),
             ge(add(add(LAM_F, B_F, Fr(-1)), const(-2), Fr(1)), const(G1_LOW), False)]
    cons += [ge(F({0: Fr(1)}, Fr(0)), F({g: Fr(1)}, Fr(0)), False) for g in GV[1:]]
    two_l = add(L_F, L_F, Fr(1))
    for i in range(N):
        for j in range(i + 1, N):
            arc = ccw(i, j - i)
            cons.append(ge(arc, D(i, j), False))
            cons.append(ge(add(two_l, arc, Fr(-1)), D(i, j), False))
            cons.append(ge(LAM_F, add(D(i, j), D(i, N + j), Fr(1)), False))
    for a, b, c in itertools.combinations(range(2 * N), 3):
        for x, y, z in ((a, b, c), (a, c, b), (b, c, a)):
            lhs = add(D(x, z), D(z, y), Fr(1))
            rhs = D(x, y)
            if add(lhs, rhs, Fr(-1))[0]:
                cons.append(ge(lhs, rhs, False))
    for a, b, c, d in itertools.combinations(range(N), 4):
        diag = add(D(a, c), D(b, d), Fr(1))
        cons.append(ge(diag, add(D(a, b), D(c, d), Fr(1)), False))
        cons.append(ge(diag, add(D(a, d), D(b, c), Fr(1)), False))
    return cons


def chain_constraints(u: int, chain: list[int]) -> list:
    """Mon and flat-midpoint constraints for points of chain in order on a half from u (all within the half)."""
    cons = []
    for v, w in zip(chain, chain[1:]):
        if add(D(u, w), D(u, v), Fr(-1))[0]:
            cons.append(ge(D(u, w), D(u, v), False))
    for a_, b_ in itertools.combinations(range(len(chain)), 2):
        q, r = chain[a_], chain[b_]
        lhs = add(add(D(u, q), D(q, r), Fr(1)), D(u, (r + N) % (2 * N)), Fr(2))
        rhs = add(const(4), D(u, r), Fr(1))
        if add(lhs, rhs, Fr(-1))[0]:
            cons.append(ge(rhs, lhs, False))
    return cons


def side_structures(i: int) -> list[tuple]:
    """(side, r, m, A, W, constraints) for every side of point i with m >= 2."""
    out = []
    two_l = add(L_F, L_F, Fr(1))
    for side in (0, 1):
        for r in range(0, N - 2):
            for m in range(2, N - r):
                if side == 0:
                    pts = [(i + k) % N for k in range(1, N)]
                    o = [ccw(i, k) for k in range(1, N)]           # o[k-1]: arc to the k-th point
                else:
                    pts = [(i - k) % N for k in range(1, N)]
                    o = [add(two_l, ccw(i, N - k), Fr(-1)) for k in range(1, N)]   # clockwise arcs
                # all strict: configurations with an arc offset equal to Lambda, L or 2L - Lambda are covered by
                # continuity of OPT in the points (see the docstring)
                cons = []
                if r >= 1:
                    cons.append(ge(LAM_F, o[r - 1], True))
                cons.append(ge(o[r], LAM_F, True))
                cons.append(ge(L_F, o[r + m - 1], True))
                if r + m <= N - 2:
                    cons.append(ge(o[r + m], L_F, True))
                # e-arc bounds: points k <= r + m lie within L on this side, the others beyond
                for k in range(1, N):
                    j = pts[k - 1]
                    if k <= r + m:
                        cons.append(ge(add(L_F, o[k - 1], Fr(-1)), D(i, N + j), False))
                    else:
                        cons.append(ge(add(o[k - 1], L_F, Fr(-1)), D(i, N + j), False))
                A = pts[:r]
                W = pts[r:r + m]
                cons += chain_constraints(i, A + W)
                for l, a in enumerate(A):
                    cons += chain_constraints(a, A[l + 1:] + W + [N + i])
                out.append((side, r, m, A, W, cons))
    return out


def walker_times(i: int, A: list[int], W: list[int]) -> tuple[list[Form], list[Form]]:
    """Wake-up times ta_l of A by the walker, and T_jw (jw = 0..m) of the walker continuing into W."""
    ta = []
    cur = const(1)
    last = i
    for a in A:
        cur = add(cur, D(last, a), Fr(1))
        ta.append(cur)
        last = a
    T = [cur]
    for x in W:
        cur = add(cur, D(last, x), Fr(1))
        T.append(cur)
        last = x
    return ta, T


def server_late(i: int, A: list[int], W: list[int], ta: list[Form], jw: int, k0: int) -> list:
    """Server late at every remaining window point W[jw..m-1], walking forward for k <= k0, back for k > k0."""
    m = len(W)
    cons = []
    for k in range(jw, m):
        if k <= k0:
            walk = ZERO
            for q in range(k, m - 1):
                walk = add(walk, D(W[q], W[q + 1]), Fr(1))
        else:
            walk = ZERO
            for q in range(k, jw, -1):
                walk = add(walk, D(W[q], W[q - 1]), Fr(1))
        arrs = [add(const(1), D(W[k], i), Fr(1))] if not A else [add(ta[l], D(W[k], a), Fr(1)) for l, a in enumerate(A)]
        for af in arrs:
            cons.append(ge(add(af, walk, Fr(1)), K_F, True))
    return cons


def combinatorial_order(chosen: list[tuple[int, int, int]]) -> list[int]:
    """Cyclic order of the 2n points +-p_i at a leaf, from the chosen (side, r, m) of every point i.

    Side + of i puts the first r + m points after i within L counterclockwise and the rest beyond; side - puts the
    last r + m points within L clockwise, i.e. beyond L counterclockwise. So below(i) = {j: offset of p_j from p_i
    < L} is the first b_i points after i, and -p_i lies in the gap after point i + b_i. Antipodes in one gap keep
    the counterclockwise order of their originals, which are consecutive indices."""
    b = []
    for i, (side, r, m) in enumerate(chosen):
        b.append(r + m if side == 0 else N - 1 - (r + m))
    below = [{(i + k) % N for k in range(1, b[i] + 1)} for i in range(N)]
    for i in range(N):
        for j in range(N):
            if i != j and ((j in below[i]) == (i in below[j])):
                raise RuntimeError(f"inconsistent sides at a leaf: points {i}, {j}")
    groups: dict[int, list[int]] = {a: [] for a in range(N)}
    for j in range(N):
        groups[(j + b[j]) % N].append(j)
    order = []
    for a in range(N):
        order.append(a)
        g = groups[a]
        if len(g) == N:   # gap a longer than L: all antipodes in it, starting with -p_(a+1)
            order += [N + (a + 1 + q) % N for q in range(N)]
        elif g:
            start = [j for j in g if (j - 1) % N not in g]
            if len(start) != 1:
                raise RuntimeError(f"antipodes in gap {a} not consecutive: {g}")
            order += [N + (start[0] + q) % N for q in range(len(g))]
    return order


def float_order(gaps: list[float]) -> list[int]:
    L = sum(gaps) / 2
    pos = [sum(gaps[:k]) for k in range(N)]
    pos = pos + [(x + L) % (2 * L) for x in pos]
    order = sorted(range(2 * N), key=lambda v: pos[v])
    k = order.index(0)
    return order[k:] + order[:k]


def full_order_constraints(order: list[int]) -> list:
    """Level 2 at a leaf: Mon and the flat-midpoint chains on both halves of every one of the 2n points, and the
    quadrilateral inequalities for every four of them, for the cyclic order of the 2n points fixed at the leaf."""
    where = {v: k for k, v in enumerate(order)}
    cons = []
    for u in range(2 * N):
        k = where[u]
        ccw_half = [order[(k + q) % (2 * N)] for q in range(1, N)]       # strictly between u and -u, ccw
        cw_half = [order[(k - q) % (2 * N)] for q in range(1, N)]
        if order[(k + N) % (2 * N)] != (u + N) % (2 * N):
            raise RuntimeError("order not centrally symmetric")
        cons += chain_constraints(u, ccw_half + [(u + N) % (2 * N)])
        cons += chain_constraints(u, cw_half + [(u + N) % (2 * N)])
    for a, b, c, d in itertools.combinations(order, 4):
        diag = add(D(a, c), D(b, d), Fr(1))
        for x in (add(D(a, b), D(c, d), Fr(1)), add(D(a, d), D(b, c), Fr(1))):
            if add(diag, x, Fr(-1))[0]:
                cons.append(ge(diag, x, False))
    return cons


# ---- LP machinery (as checks/arc_exact.py) ----

def to_arrays(cons: list) -> tuple:
    m = len(cons)
    A = np.zeros((m, NV))
    c = np.zeros(m)
    s = np.zeros(m)
    for j, (coef, cst, strict) in enumerate(cons):
        for k, v in coef.items():
            A[j, k] = float(v)
        c[j] = float(cst)
        s[j] = 1.0 if strict else 0.0
    return A, c, s


def float_primal(cons: list) -> tuple[float, np.ndarray | None]:
    A, c, s = to_arrays(cons)
    # coef.x + const - t*strict >= 0  ->  -coef.x + t*strict <= const
    A_ub = np.hstack([-A, s[:, None]])
    cost = np.zeros(NV + 1)
    cost[-1] = -1.0
    bounds = [(0, float(u)) for u in UB] + [(None, 1.0)]
    res = linprog(c=cost, A_ub=A_ub, b_ub=c, bounds=bounds, method="highs")
    if res.status == 2:
        return -1.0, None
    if res.status != 0:
        raise RuntimeError(f"primal linprog status {res.status}: {res.message}")
    return -res.fun, res.x


def float_dual(cons: list) -> tuple[float, list[float]]:
    A, c, s = to_arrays(cons)
    m = len(cons)
    cost = np.concatenate([c, [float(u) for u in UB]])
    A_ub = np.hstack([A.T, -np.eye(NV)])
    A_eq = np.concatenate([s, np.zeros(NV)])[None, :]
    bounds = [(0, 1e4)] * m + [(0, None)] * NV
    res = linprog(c=cost, A_ub=A_ub, b_ub=np.zeros(NV), A_eq=A_eq, b_eq=[1.0], bounds=bounds, method="highs")
    if res.status != 0:
        raise RuntimeError(f"dual linprog status {res.status}: {res.message}")
    return res.fun, list(res.x[:m])


def dual_bound(cons: list, y: list[Fr]) -> Fr | None:
    s = sum(yj for yj, (_, _, strict) in zip(y, cons) if strict)
    if s <= 0:
        return None
    y = [yj / s for yj in y]
    val = sum(yj * cst for yj, (_, cst, _) in zip(y, cons) if yj)
    r = {}
    for yj, (coef, _, _) in zip(y, cons):
        if yj:
            for k, v in coef.items():
                r[k] = r.get(k, Fr(0)) + yj * v
    for k, v in r.items():
        if v > 0:
            val += v * UB[k]
    return val


def certified_nonpositive(cons: list, y_float: list[float]) -> bool:
    for lim in (None, 10**3, 10**6, 10**9):
        y = [Fr(max(v, 0.0)) if lim is None else Fr(max(v, 0.0)).limit_denominator(lim) for v in y_float]
        y = [v if v > 0 else Fr(0) for v in y]
        b = dual_bound(cons, y)
        if b is not None and b <= 0:
            return True
    return False


BASE = None
STRUCTS = None


def init_worker() -> None:
    global BASE, STRUCTS
    BASE = base_constraints()
    STRUCTS = [side_structures(i) for i in range(N)]


def run_task(first: int) -> str:
    base = BASE
    structs = [[STRUCTS[0][first]]] + STRUCTS[1:]
    stats = {"lp": 0, "pruned": 0, "kept_uncertified": 0, "leaves_open": 0}
    out = []

    def impossible(cons: list) -> bool:
        stats["lp"] += 1
        if MODE == "float":
            t, _ = float_primal(cons)
            return t <= 1e-7
        val, y = float_dual(cons)
        if val <= 1e-7:
            if certified_nonpositive(cons, y):
                return True
            stats["kept_uncertified"] += 1
        return False

    def point(i: int, cons: list, chosen: list) -> None:
        if i == N:
            # a leaf is closed only by impossible() on the level-2 system (a certificate in exact mode)
            order = combinatorial_order(chosen)
            t0, x0 = float_primal(cons)
            if t0 > 1e-6 and float_order(list(x0[:N])) != order:
                raise RuntimeError(f"combinatorial order {order} differs from the float order at a leaf")
            stats["level2"] = stats.get("level2", 0) + 1
            cons2 = cons + full_order_constraints(order)
            if impossible(cons2):
                stats["closed_level2"] = stats.get("closed_level2", 0) + 1
                return
            t, x = float_primal(cons2)
            stats["leaves_open"] += 1
            if stats["leaves_open"] <= MAX_LEAVES:
                if x is None:
                    out.append(f"open leaf: float LP infeasible but not certified; sides {chosen}")
                else:
                    gaps = x[:N]
                    L = sum(gaps) / 2
                    out.append(f"open leaf: float t {t:.3e}, L {L:.6f}, beta {x[BV]:.6f}, Lambda {L - x[BV]:.6f}, "
                               f"sides {chosen}, gaps " + " ".join(f"{g:.9f}" for g in gaps))
            return
        for side, r, m, A, W, scons in structs[i]:
            c1 = cons + scons
            if impossible(c1):
                stats["pruned"] += 1
                continue
            ta, T = walker_times(i, A, W)
            js = [m] if not A else list(range(1, m + 1))
            for J in js:
                c2 = c1 + [ge(T[J], K_F, True)]
                if impossible(c2):
                    stats["pruned"] += 1
                    continue
                jws = [0] if not A else list(range(0, J))
                splits(i, A, W, ta, jws, 0, c2, chosen + [(side, r, m)])

    def splits(i: int, A: list, W: list, ta: list, jws: list, pos: int, cons: list, chosen: list) -> None:
        if pos == len(jws):
            point(i + 1, cons, chosen)
            return
        jw = jws[pos]
        for k0 in range(jw - 1, len(W)):
            c3 = cons + server_late(i, A, W, ta, jw, k0)
            if impossible(c3):
                stats["pruned"] += 1
                continue
            splits(i, A, W, ta, jws, pos + 1, c3, chosen)

    point(0, base, [])
    side, r, m = STRUCTS[0][first][:3]
    return "\n".join(out + [f"task {first} (side {side}, r {r}, m {m}): {stats}"])


def main() -> None:
    init_worker()
    print(f"n {N}, g1 >= {G1_LOW}, beta <= {B_HIGH}, Lambda in [{LAM_LO}, {LAM_HI}], mode {MODE}, base rows {len(BASE)}, "
          f"structures per point {len(STRUCTS[0])}", flush=True)
    total = {"tasks": 0, "lp": 0, "kept_uncertified": 0, "leaves_open": 0, "closed_level2": 0}
    with Pool(WORKERS, initializer=init_worker) as pool:
        tasks = [int(v) for v in os.environ["TASKS"].split(",")] if os.environ.get("TASKS") else list(range(len(STRUCTS[0])))
        for res in pool.imap_unordered(run_task, tasks):
            print(res, flush=True)
            st = ast.literal_eval(res.splitlines()[-1].split(": ", 1)[1])
            total["tasks"] += 1
            for key in ("lp", "kept_uncertified", "leaves_open", "closed_level2"):
                total[key] += st.get(key, 0)
    print(f"done: {total} (of {len(tasks)} tasks)", flush=True)


if __name__ == "__main__":
    main()
