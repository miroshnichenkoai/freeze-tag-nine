"""Refutation tree for the nine-point chord statement: chord_exact.py with a free order of case splits.

The constraint families, the side structures, J and the splits k0 are those of chord_exact.py (functions copied
verbatim). What changes is only the order in which the disjunctions are expanded, optional intermediate splits
and optional extra valid rows, all controlled by environment variables:

  ORDER    fixed: points 0..8 in turn, inside a point structure, J, then the splits jw = 0, 1, ... (chord_exact.py)
           point: like fixed inside a point, but the next point is chosen by a lookahead LP on all structures of
                  every unassigned point (fewest surviving structures, ties by SCORE, then lowest index)
           pointv: like point, but inside a point the splits jw are taken in the order of fewest survivors
           var:   any open variable (top choice of an unassigned point, J of a point with a structure, a split of a
                  point with J) with the fewest surviving options
  BGROUP   1: split a point first on b_i (number of points at ccw offset < L from p_i), with the rows that every
           structure with this b_i has (intersection of their row sets, so the split is implied by the structure
           split), then on the structure inside the group. With ORDER point/var all b_i come first.
           2: the same split, but taken when the point is chosen (by its surviving structures), so that the
           point is split on b_i and then at once on the structures of the group
           3: as 2, with one more level between b_i and the structure: the side (rows common to the structures
           with this b_i and this side, again an intersection)
  L2EARLY  1: once every b_i is fixed (so the cyclic order of the 18 points is fixed), add the level-2 rows of that
           order to every node below (they hold at the true values whenever the order is the fixed one)
  REFLECT  1: add g_1 >= g_8. Valid: for a linear reflection R the mirror image (RK, RP) of a counterexample is a
           counterexample (R is an isometry onto the norm with ball RK: OPT, L, Lambda, beta, the norm functional
           of g1 and nondegeneracy are kept); labelled q_k = R p_(1-k) it is ccw with gaps g'_k = g_(-k), so g'_0 = g_0
           is still a largest gap and g'_1 = g_8, g'_8 = g_1; one of the two labelled sets has g_1 >= g_8. Nothing
           about sides is assumed: every point still gets all 56 structures (R maps side + of p_i to side - of
           q_(1-i), so the symmetry could not restrict the sides of one fixed point).
  SPLIT    depth expanded in the main process; frontier nodes are pool tasks
  WITNESS  1: an option is alive without an LP when a stored feasible point of an earlier LP satisfies its rows
           with strict slack > 2e-7 (only saves LPs; a dead option is always shown dead by an LP)
  SCORE    ad: fewest surviving options, ties by fewest dead options; amd: ties by most dead options; ag: ties by
           the dead options counted as with BGROUP 2 (a b-group whose structures are all dead counts once);
           aw: as ag, but a surviving structure counts with its number of J values (m, or 1 when r = 0);
           aw2: as aw with weight m (m + 1) / 2, the number of pairs (J, jw) (1 when r = 0)
  CERT_DEN exact mode: exact_first rounds the float multipliers as chord_exact.py (exact binary value first, then
           denominators up to 1e3, 1e6, 1e9); small_first tries denominators up to 1e2, 1e3, 1e4, 1e6, 1e9, then the
           exact value (smaller rationals; any rounding that passes the check is a valid certificate)
  REUSE    1: a dead option found by a lookahead LP keeps that certificate in the whole subtree (valid there since
           rows only grow); 0: every pruned node of the final tree gets its own LP at that node

  EXPORT   a directory: write the final tree (exact mode only) as rows.json and tree.json there; the search is
           unchanged, export_walk checks every certificate against the row set of its kid before writing (format:
           export/README.txt; independent check of the files: verify_export.py)

Certificates of the final tree = pruned nodes + closed leaves (occurrences); "distinct" counts different
certificates (row support in float mode, rows with multipliers in exact mode). Nonzeros: rows with a nonzero
multiplier (float: HiGHS marginals > 1e-9; exact: rational multipliers > 0); digits (exact only): decimal digits
of numerators and denominators of the normalized multipliers. certs_arc / distinct_arc: certificates whose rows
involve only the gaps and beta (offsets against L and Lambda; no distances).
Usage: python3 chord_tree.py <G1_LOW> <B_HIGH> <LAM_LO> <LAM_HI> <float|exact> <WORKERS>
"""
import ast
import hashlib
import itertools
import json
import os
import sys
import time
from fractions import Fraction as Fr
from multiprocessing import Pool

import numpy as np
from scipy.optimize import linprog

if len(sys.argv) != 7:
    print(__doc__)
    sys.exit(3)
N = 9
G1_LOW, B_HIGH, LAM_LO, LAM_HI = (Fr(x) for x in sys.argv[1:5])
MODE = sys.argv[5]
WORKERS = int(sys.argv[6])
if MODE not in ("float", "exact"):
    print(__doc__)
    sys.exit(3)
ORDER = os.environ["ORDER"]
BGROUP = int(os.environ["BGROUP"])
if BGROUP not in (0, 1, 2, 3):
    raise SystemExit(f"BGROUP must be 0, 1, 2 or 3, got {BGROUP}")
L2EARLY = os.environ["L2EARLY"] == "1"
REFLECT = os.environ["REFLECT"] == "1"
SPLIT = int(os.environ["SPLIT"])
WITNESS = os.environ["WITNESS"] == "1"
REUSE = os.environ["REUSE"] == "1"
SCORE = os.environ["SCORE"]
CERT_DEN = os.environ.get("CERT_DEN", "exact_first")
if CERT_DEN not in ("exact_first", "small_first"):
    raise SystemExit(f"CERT_DEN must be exact_first or small_first, got {CERT_DEN}")
DEN_ORDER = (None, 10**3, 10**6, 10**9) if CERT_DEN == "exact_first" else (10**2, 10**3, 10**4, 10**6, 10**9, None)
EXPORT = os.environ.get("EXPORT", "")
if EXPORT and (MODE != "exact" or os.environ.get("TASKS")):
    raise SystemExit("EXPORT needs mode exact and no TASKS")
if SCORE not in ("ad", "amd", "ag", "aw", "aw2"):
    raise SystemExit(f"SCORE must be ad, amd, ag, aw or aw2, got {SCORE}")
if ORDER not in ("fixed", "point", "pointv", "var"):
    raise SystemExit(f"ORDER must be fixed, point, pointv or var, got {ORDER}")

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
    if REFLECT:
        cons.append(ge(F({1: Fr(1)}, Fr(0)), F({N - 1: Fr(1)}, Fr(0)), False))   # g_1 >= g_8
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
                cons = []
                if r >= 1:
                    cons.append(ge(LAM_F, o[r - 1], True))
                cons.append(ge(o[r], LAM_F, True))
                cons.append(ge(L_F, o[r + m - 1], True))
                if r + m <= N - 2:
                    cons.append(ge(o[r + m], L_F, True))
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


def b_of(side: int, r: int, m: int) -> int:
    return r + m if side == 0 else N - 1 - (r + m)


def order_from_b(b: list[int]) -> list[int]:
    """combinatorial_order of chord_exact.py, from b_i directly (b_i = r + m on side +, N - 1 - (r + m) on side -)."""
    below = [{(i + k) % N for k in range(1, b[i] + 1)} for i in range(N)]
    for i in range(N):
        for j in range(N):
            if i != j and ((j in below[i]) == (i in below[j])):
                raise RuntimeError(f"inconsistent sides: points {i}, {j}")
    groups: dict[int, list[int]] = {a: [] for a in range(N)}
    for j in range(N):
        groups[(j + b[j]) % N].append(j)
    order = []
    for a in range(N):
        order.append(a)
        g = groups[a]
        if len(g) == N:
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
    where = {v: k for k, v in enumerate(order)}
    cons = []
    for u in range(2 * N):
        k = where[u]
        ccw_half = [order[(k + q) % (2 * N)] for q in range(1, N)]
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


# ---- row pool: every row gets an id; float copies in growing arrays ----

ROWS: list = []
ROW_ID: dict = {}
FA = np.zeros((0, NV))
FC = np.zeros(0)
FS = np.zeros(0)
_NROW = 0


def row_key(r: tuple) -> tuple:
    return tuple(sorted(r[0].items())), r[1], r[2]


def rids(cons: list) -> np.ndarray:
    global FA, FC, FS, _NROW
    out = []
    for r in cons:
        k = row_key(r)
        i = ROW_ID.get(k)
        if i is None:
            i = len(ROWS)
            ROW_ID[k] = i
            ROWS.append(r)
            if i >= FA.shape[0]:
                cap = max(1024, 2 * FA.shape[0])
                FA = np.vstack([FA, np.zeros((cap - FA.shape[0], NV))])
                FC = np.concatenate([FC, np.zeros(cap - FC.shape[0])])
                FS = np.concatenate([FS, np.zeros(cap - FS.shape[0])])
            for kk, v in r[0].items():
                FA[i, kk] = float(v)
            FC[i] = float(r[1])
            FS[i] = 1.0 if r[2] else 0.0
            _NROW = i + 1
        out.append(i)
    return np.unique(np.array(out, dtype=np.int64))


# ---- LP ----

COST = np.zeros(NV + 1)
COST[-1] = -1.0
BOUNDS = [(0, float(u)) for u in UB] + [(None, 1.0)]
STATS: dict = {}


def lp_primal(idx: np.ndarray) -> tuple[float, np.ndarray | None, np.ndarray | None]:
    """max t; returns (t, x, row multipliers) (x None when infeasible for every t, multipliers None then)."""
    STATS["lp"] += 1
    A = FA[idx]
    A_ub = np.hstack([-A, FS[idx][:, None]])
    res = linprog(c=COST, A_ub=A_ub, b_ub=FC[idx], bounds=BOUNDS, method="highs")
    if res.status == 2:
        return -1.0, None, None
    if res.status != 0:
        raise RuntimeError(f"primal linprog status {res.status}: {res.message}")
    return -res.fun, res.x, -res.ineqlin.marginals


def lp_dual(idx: np.ndarray, counter: str) -> tuple[float, np.ndarray]:
    STATS[counter] += 1
    A = FA[idx]
    c = FC[idx]
    s = FS[idx]
    m = len(idx)
    cost = np.concatenate([c, [float(u) for u in UB]])
    A_ub = np.hstack([A.T, -np.eye(NV)])
    A_eq = np.concatenate([s, np.zeros(NV)])[None, :]
    bounds = [(0, 1e4)] * m + [(0, None)] * NV
    res = linprog(c=cost, A_ub=A_ub, b_ub=np.zeros(NV), A_eq=A_eq, b_eq=[1.0], bounds=bounds, method="highs")
    if res.status != 0:
        raise RuntimeError(f"dual linprog status {res.status}: {res.message}")
    return res.fun, res.x[:m]


def dual_bound(rows: list, y: list[Fr]) -> Fr | None:
    s = sum(yj for yj, (_, _, strict) in zip(y, rows) if strict)
    if s <= 0:
        return None
    y = [yj / s for yj in y]
    val = sum(yj * cst for yj, (_, cst, _) in zip(y, rows) if yj)
    r = {}
    for yj, (coef, _, _) in zip(y, rows):
        if yj:
            for k, v in coef.items():
                r[k] = r.get(k, Fr(0)) + yj * v
    for k, v in r.items():
        if v > 0:
            val += v * UB[k]
    return val


def certify(idx: np.ndarray, y_float: np.ndarray) -> tuple[str, int] | None:
    """Rational certificate from float multipliers (as chord_exact.certified_nonpositive): (digest, nonzeros)."""
    nz = [k for k in range(len(idx)) if y_float[k] > 0.0]
    rows = [ROWS[int(idx[k])] for k in nz]
    for lim in DEN_ORDER:
        y = [Fr(float(y_float[k])) if lim is None else Fr(float(y_float[k])).limit_denominator(lim) for k in nz]
        y = [v if v > 0 else Fr(0) for v in y]
        b = dual_bound(rows, y)
        if b is not None and b <= 0:
            s = sum(yj for yj, r in zip(y, rows) if r[2])
            items = sorted((row_key(r), yj / s) for yj, r in zip(y, rows) if yj)
            digits = sum(len(str(abs(v.numerator))) + len(str(v.denominator)) for _, v in items)
            arc = int(all(k <= BV for r in rows for k in r[0]))
            return hashlib.sha1(repr(items).encode()).hexdigest(), len(items), digits, arc, tuple(items)
    return None


def float_cert(idx: np.ndarray, mult: np.ndarray | None) -> tuple[str, int]:
    """Float-mode certificate identity: support (rows with multiplier > 1e-9)."""
    if mult is None:
        _, y = lp_dual(idx, "lp_nnz")
        mult = y
    sup = sorted(row_key(ROWS[int(idx[k])]) for k in range(len(idx)) if mult[k] > 1e-9)
    arc = int(all(k <= BV for r in sup for k, _ in r[0]))
    return hashlib.sha1(repr(sup).encode()).hexdigest(), len(sup), 0, arc, None


def test(idx: np.ndarray) -> tuple[str, object]:
    """('alive', x) or ('dead', (digest, nonzeros)); an uncertifiable exact case is alive with x None."""
    t, x, mult = lp_primal(idx)
    if t > 1e-7:
        return "alive", x
    if MODE == "float":
        return "dead", float_cert(idx, mult)
    val, y = lp_dual(idx, "lp")
    if val <= 1e-7:
        c = certify(idx, y)
        if c is not None:
            return "dead", c
    STATS["kept_uncertified"] += 1
    return "alive", None


# ---- decision model ----
# state: tuple over points of (b, s, J, ks, h); b only with BGROUP, h (side) only with BGROUP 3; ks a tuple
# (k0 or None per jw) once J is set

BASE_IDS = None
STRUCTS = None       # STRUCTS[i][s] = (side, r, m, A, W, ta, T, b)
S_IDS = None         # S_IDS[i][s]: row ids
B_IDS = None         # B_IDS[i][v]: row ids (intersection over the structures with b = v)
GROUP = None         # GROUP[i][v]: structure indices with b = v
H_IDS = None         # H_IDS[i][(v, side)]: row ids (intersection over the structures with b = v on this side)
GROUP2 = None        # GROUP2[i][(v, side)]: structure indices
_J_CACHE: dict = {}
_K_CACHE: dict = {}
_L2_CACHE: dict = {}


def init_worker() -> None:
    global BASE_IDS, STRUCTS, S_IDS, B_IDS, GROUP, H_IDS, GROUP2
    BASE_IDS = rids(base_constraints())
    STRUCTS, S_IDS, B_IDS, GROUP, H_IDS, GROUP2 = [], [], [], [], [], []
    for i in range(N):
        st, si = [], []
        grp = {v: [] for v in range(N)}
        for s, (side, r, m, A, W, cons) in enumerate(side_structures(i)):
            ta, T = walker_times(i, A, W)
            b = b_of(side, r, m)
            st.append((side, r, m, A, W, ta, T, b))
            si.append(rids(cons))
            grp[b].append(s)
        bi = {}
        for v in range(N):
            common = set(si[grp[v][0]].tolist())
            for s in grp[v][1:]:
                common &= set(si[s].tolist())
            bi[v] = np.array(sorted(common), dtype=np.int64)
        g2 = {}
        for s, t in enumerate(st):
            g2.setdefault((t[7], t[0]), []).append(s)
        hi = {}
        for key, ss in g2.items():
            common = set(si[ss[0]].tolist())
            for s in ss[1:]:
                common &= set(si[s].tolist())
            hi[key] = np.array(sorted(common), dtype=np.int64)
        H_IDS.append(hi)
        GROUP2.append(g2)
        STRUCTS.append(st)
        S_IDS.append(si)
        B_IDS.append(bi)
        GROUP.append(grp)
    for k in STATS_KEYS:
        STATS[k] = 0


STATS_KEYS = ("lp", "lp_nnz", "certs", "certs_b", "certs_h", "certs_s", "certs_J", "certs_k", "nnz", "digits", "certs_arc", "nodes", "leaves", "closed_level2", "leaves_open", "kept_uncertified",
              "witness_hits")


def j_ids(i: int, s: int, J: int) -> np.ndarray:
    key = (i, s, J)
    if key not in _J_CACHE:
        T = STRUCTS[i][s][6]
        _J_CACHE[key] = rids([ge(T[J], K_F, True)])
    return _J_CACHE[key]


def jws_of(i: int, s: int, J: int) -> list[int]:
    return [0] if not STRUCTS[i][s][3] else list(range(0, J))


def k_ids(i: int, s: int, jw: int, k0: int) -> np.ndarray:
    key = (i, s, jw, k0)
    if key not in _K_CACHE:
        side, r, m, A, W, ta, T, b = STRUCTS[i][s]
        _K_CACHE[key] = rids(server_late(i, A, W, ta, jw, k0))
    return _K_CACHE[key]


def b_known(p: tuple, i: int) -> int | None:
    if p[1] is not None:
        return STRUCTS[i][p[1]][7]
    return p[0]


def l2_ids(order: tuple) -> np.ndarray:
    if order not in _L2_CACHE:
        _L2_CACHE[order] = rids(full_order_constraints(list(order)))
    return _L2_CACHE[order]


def point_complete(p: tuple) -> bool:
    return p[1] is not None and p[2] is not None and all(k is not None for k in p[3])


def state_rows(state: tuple) -> np.ndarray:
    parts = [BASE_IDS]
    for i, (b, s, J, ks, h) in enumerate(state):
        if b is not None:
            parts.append(B_IDS[i][b])
        if h is not None:
            parts.append(H_IDS[i][(b, h)])
        if s is not None:
            parts.append(S_IDS[i][s])
        if J is not None:
            parts.append(j_ids(i, s, J))
            for jw, k0 in zip(jws_of(i, s, J), ks):
                if k0 is not None:
                    parts.append(k_ids(i, s, jw, k0))
    if L2EARLY:
        bs = [b_known(p, i) for i, p in enumerate(state)]
        if all(v is not None for v in bs):
            parts.append(l2_ids(tuple(order_from_b(bs))))
    return np.unique(np.concatenate(parts))


def open_vars(state: tuple) -> list[tuple]:
    """Every variable that may be branched on now, in the canonical order of chord_exact.py."""
    out = []
    for i, (b, s, J, ks, h) in enumerate(state):
        if s is None:
            if BGROUP == 1 and b is None:
                out.append(("b", i))
            elif BGROUP == 3 and b is not None and h is None:
                out.append(("h", i))
            else:
                out.append(("s", i))
        elif J is None:
            out.append(("J", i))
        else:
            for p, k0 in enumerate(ks):
                if k0 is None:
                    out.append(("k", i, p))
    return out


def var_options(var: tuple, state: tuple) -> list[int]:
    i = var[1]
    b, s, J, ks, h = state[i]
    if var[0] == "b":
        return list(range(N))
    if var[0] == "h":
        return sorted(side for (v, side) in GROUP2[i] if v == b)
    if var[0] == "s":
        if h is not None:
            return GROUP2[i][(b, h)]
        return GROUP[i][b] if b is not None else list(range(len(STRUCTS[i])))
    if var[0] == "J":
        m = STRUCTS[i][s][2]
        return [m] if not STRUCTS[i][s][3] else list(range(1, m + 1))
    jw = jws_of(i, s, J)[var[2]]
    return list(range(jw - 1, STRUCTS[i][s][2]))


def option_ids(var: tuple, opt: int, state: tuple) -> np.ndarray:
    i = var[1]
    b, s, J, ks, h = state[i]
    if var[0] == "b":
        return B_IDS[i][opt]
    if var[0] == "h":
        return H_IDS[i][(b, opt)]
    if var[0] == "s":
        return S_IDS[i][opt]
    if var[0] == "J":
        return j_ids(i, s, opt)
    return k_ids(i, s, jws_of(i, s, J)[var[2]], opt)


def apply(state: tuple, var: tuple, opt: int) -> tuple:
    i = var[1]
    b, s, J, ks, h = state[i]
    if var[0] == "b":
        p = (opt, None, None, None, None)
    elif var[0] == "h":
        p = (b, None, None, None, opt)
    elif var[0] == "s":
        p = (b, opt, None, None, h)
    elif var[0] == "J":
        p = (b, s, opt, tuple([None] * len(jws_of(i, s, opt))), h)
    else:
        ks = list(ks)
        ks[var[2]] = opt
        p = (b, s, J, tuple(ks), h)
    return state[:i] + (p,) + state[i + 1:]


def satisfied(ids: np.ndarray, w: np.ndarray) -> bool:
    if len(ids) == 0:
        return True
    sl = FA[ids] @ w[:NV] + FC[ids]
    st = FS[ids] > 0
    return bool(np.all(sl[st] > 2e-7) and np.all(sl[~st] >= -1e-9))


def evaluate(var: tuple, opt: int, state: tuple, rows: np.ndarray, dead: dict, wit: list) -> tuple[str, object]:
    key = (var, opt)
    if key in dead:
        return "dead", dead[key]
    oid = option_ids(var, opt, state)
    if WITNESS:
        for w in wit:
            if satisfied(oid, w):
                STATS["witness_hits"] += 1
                return "alive", w
    res = test(np.union1d(rows, oid))
    if res[0] == "dead" and REUSE:
        dead[key] = res[1]
    return res


def candidates(state: tuple) -> list[tuple]:
    ov = open_vars(state)
    if ORDER == "fixed":
        return ov[:1]
    if BGROUP == 1 and any(v[0] == "b" for v in ov):
        return [v for v in ov if v[0] == "b"]
    if ORDER in ("point", "pointv"):
        busy = [v for v in ov if v[0] in ("J", "k", "h") or (v[0] == "s" and state[v[1]][0] is not None)]
        if busy:
            return busy[:1] if ORDER == "point" else [v for v in busy if v[1] == busy[0][1]]
        return [v for v in ov if v[0] == "s"]
    return ov


def weighted_alive(var: tuple, state: tuple, res: list, score: str) -> int:
    """Surviving options of var; a surviving structure counts with a weight (see SCORE)."""
    if var[0] != "s":
        return sum(1 for _, r in res if r[0] == "alive")
    i = var[1]
    out = 0
    for o, r in res:
        if r[0] == "alive":
            m = STRUCTS[i][o][2]
            out += 1 if not STRUCTS[i][o][3] else (m if score == "aw" else m * (m + 1) // 2)
    return out


def grouped_cost(var: tuple, state: tuple, res: list) -> int:
    """Dead options of var, a b-group with no surviving structure counted once (for a structure split with b open)."""
    if not (var[0] == "s" and BGROUP in (2, 3) and state[var[1]][0] is None):
        return sum(1 for _, r in res if r[0] == "dead")
    status = {o: r[0] for o, r in res}
    cost = 0
    for v in range(N):
        g = GROUP[var[1]][v]
        nd = sum(1 for s in g if status[s] == "dead")
        cost += 1 if nd == len(g) else nd
    return cost


def leaf(state: tuple, rows: np.ndarray, certs: dict) -> dict | None:
    """Level-2 closure of a completed state; returns the export record {"leaf": ...} when closed."""
    STATS["leaves"] += 1
    bs = [b_known(p, i) for i, p in enumerate(state)]
    order = order_from_b(bs)
    if L2EARLY:
        STATS["leaves_open"] += 1   # rows already contain level 2 and the node is feasible
        if EXPORT:
            raise RuntimeError("open leaf: nothing to export")
        return None
    t0, x0, _ = lp_primal(rows)
    STATS["lp"] -= 1   # sanity LP, as chord_exact.py (not counted there)
    if t0 > 1e-6 and float_order(list(x0[:N])) != order:
        raise RuntimeError(f"combinatorial order {order} differs from the float order at a leaf")
    kind, info = test(np.union1d(rows, l2_ids(tuple(order))))
    if kind == "dead":
        STATS["closed_level2"] += 1
        STATS["certs"] += 1
        STATS["nnz"] += info[1]
        STATS["digits"] += info[2]
        STATS["certs_arc"] += info[3]
        certs[info[0]] = info[1:]
        return {"leaf": {"order": order, "cert": info[4]}}
    STATS["leaves_open"] += 1
    if EXPORT:
        raise RuntimeError(f"open leaf at {state}: nothing to export")
    return None


def search(state: tuple, dead: dict, wit: list, depth: int, certs: dict, frontier: list | None) -> dict | None:
    """Expands the node; returns its export record (a node, a leaf record or a pool-task placeholder)."""
    if frontier is not None and depth == SPLIT:
        frontier.append((state, dict(dead), list(wit)))
        return {"task": len(frontier) - 1}
    rows = state_rows(state)
    if all(point_complete(p) for p in state):
        return leaf(state, rows, certs)
    STATS["nodes"] += 1
    dead = dict(dead)
    cands = candidates(state)
    results = {}
    if len(cands) == 1:
        var = cands[0]
    else:
        best = None
        for v in cands:
            res = [(o, evaluate(v, o, state, rows, dead, wit)) for o in var_options(v, state)]
            results[v] = res
            alive = sum(1 for _, r in res if r[0] == "alive")
            if SCORE == "ad":
                score = (alive, len(res) - alive)
            elif SCORE == "amd":
                score = (alive, alive - len(res))
            elif SCORE == "ag":
                score = (alive, grouped_cost(v, state, res))
            else:
                score = (weighted_alive(v, state, res, SCORE), grouped_cost(v, state, res))
            if best is None or score < best[0]:
                best = (score, v)
        var = best[1]
    if BGROUP in (2, 3) and var[0] == "s" and state[var[1]][0] is None:
        var = ("b", var[1])   # the chosen point is split on b first, then on the structures of its group
    if var in results:
        res = results[var]
    else:
        res = [(o, evaluate(var, o, state, rows, dead, wit)) for o in var_options(var, state)]
    pool_w = [r[1] for v in results.values() for _, r in v if r[0] == "alive" and r[1] is not None]
    node = {"var": list(var), "kids": []}
    for o, (kind, info) in res:
        if kind == "dead":
            STATS["certs"] += 1
            STATS["certs_" + var[0]] += 1
            STATS["nnz"] += info[1]
            STATS["digits"] += info[2]
            STATS["certs_arc"] += info[3]
            certs[info[0]] = info[1:]
            node["kids"].append({"cert": info[4]})
            continue
        child = apply(state, var, o)
        cw = []
        if WITNESS:
            crow = state_rows(child)
            new = np.setdiff1d(crow, rows)
            seen = set()
            for w in ([info] if info is not None else []) + pool_w + wit:
                if id(w) in seen:
                    continue
                seen.add(id(w))
                if satisfied(new, w):
                    cw.append(w)
                if len(cw) >= 24:
                    break
        node["kids"].append(search(child, dead, cw, depth + 1, certs, frontier))
    return node


def run_task(task: tuple) -> tuple:
    state, dead, wit = task
    for k in STATS_KEYS:
        STATS[k] = 0
    certs: dict = {}
    t0 = time.time()
    tree = search(state, dead, wit, 0, certs, None)
    return dict(STATS), certs, time.time() - t0, tree if EXPORT else None


def fill_tasks(rec: dict, subtrees: dict) -> dict:
    """Replaces the pool-task placeholders of the main-process tree by the subtrees the workers returned."""
    if "task" in rec:
        return subtrees[rec["task"]]
    if "kids" in rec:
        return {"var": rec["var"], "kids": [fill_tasks(k, subtrees) for k in rec["kids"]]}
    return rec


def fr_str(v: Fr) -> str:
    return f"{v.numerator}/{v.denominator}"


def key_id(key: tuple) -> int:
    """Row id in this process for a row given by its content key (registers it if new)."""
    i = ROW_ID.get(key)
    if i is None:
        i = int(rids([(dict(key[0]), key[1], key[2])])[0])
    return i


def export_cert(items: tuple, allowed: set) -> list:
    out = []
    for key, y in items:
        rid = key_id(key)
        if rid not in allowed:
            raise RuntimeError(f"certificate row {rid} not in the row set of its node")
        out.append([rid, fr_str(y)])
    rows = [ROWS[r] for r, _ in out]
    ys = [Fr(y) for _, y in out]
    b = dual_bound(rows, ys)
    if b is None or b > 0 or any(y <= 0 for y in ys):
        raise RuntimeError(f"certificate fails the exact check: bound {b}")
    return out


def export_walk(rec: dict, state: tuple, counts: dict) -> dict:
    """Export record of an internal node at state; checks the tree against the search model while walking:
    the variable is open at state, the kids are exactly var_options in order, a leaf is a completed state with
    the order of order_from_b, every certificate uses only rows of its kid (plus level 2 at leaves) and passes
    the exact bound."""
    rows = state_rows(state)
    var = tuple(rec["var"])
    allowed = open_vars(state)
    if BGROUP in (2, 3):
        allowed += [("b", v[1]) for v in allowed if v[0] == "s" and state[v[1]][0] is None]
    if var not in allowed:
        raise RuntimeError(f"variable {var} not open at {state}")
    opts = var_options(var, state)
    if len(opts) != len(rec["kids"]):
        raise RuntimeError(f"{len(rec['kids'])} kids for {len(opts)} options of {var}")
    out = {"var": rec["var"], "opts": opts, "adds": [], "kids": []}
    counts["nodes"] += 1
    for o, kid in zip(opts, rec["kids"]):
        cs = apply(state, var, o)
        crow = state_rows(cs)
        if len(np.setdiff1d(rows, crow)):
            raise RuntimeError("a kid lacks rows of its node")
        out["adds"].append(np.setdiff1d(crow, rows).tolist())
        if "cert" in kid:
            counts["certs"] += 1
            out["kids"].append({"cert": export_cert(kid["cert"], set(crow.tolist()))})
        elif "leaf" in kid:
            if not all(point_complete(p) for p in cs):
                raise RuntimeError("leaf record at an incomplete state")
            order = order_from_b([b_known(p, i) for i, p in enumerate(cs)])
            if order != kid["leaf"]["order"]:
                raise RuntimeError("leaf order differs from order_from_b")
            l2 = l2_ids(tuple(order))
            counts["certs"] += 1
            counts["leaves"] += 1
            out["kids"].append({"leaf": {"order": order, "l2": np.setdiff1d(l2, crow).tolist(),
                                         "cert": export_cert(kid["leaf"]["cert"], set(np.union1d(crow, l2).tolist()))}})
        else:
            if all(point_complete(p) for p in cs):
                raise RuntimeError("internal node at a completed state")
            out["kids"].append(export_walk(kid, cs, counts))
    return out


def var_names() -> list[str]:
    names = [f"g{k}" for k in range(N)] + ["beta"]
    for i in range(N):
        for j in range(i + 1, N):
            names += [f"c{i}{j}", f"e{i}{j}"]
    return names


def export_files(tree: dict, out_dir: str, total: dict) -> None:
    os.makedirs(out_dir, exist_ok=True)
    root = tuple((None, None, None, None, None) for _ in range(N))
    base_order = []
    for r in base_constraints():
        rid = key_id(row_key(r))
        if rid not in base_order:
            base_order.append(rid)
    if sorted(base_order) != BASE_IDS.tolist():
        raise RuntimeError("base order does not match the base rows")
    refl = key_id(row_key(ge(F({1: Fr(1)}, Fr(0)), F({N - 1: Fr(1)}, Fr(0)), False))) if REFLECT else None
    counts = {"nodes": 0, "certs": 0, "leaves": 0}
    body = export_walk(tree, root, counts)
    distinct = set()

    def collect(rec: dict) -> None:
        for k in rec["kids"]:
            if "cert" in k:
                distinct.add(json.dumps(k["cert"]))
            elif "leaf" in k:
                distinct.add(json.dumps(k["leaf"]["cert"]))
            else:
                collect(k)
    collect(body)
    if counts["certs"] != total["certs"]:
        raise RuntimeError(f"exported {counts['certs']} certificates, the search counted {total['certs']}")
    rows_out = [{"id": i, "coef": [[k, fr_str(v)] for k, v in sorted(r[0].items())], "const": fr_str(r[1]),
                 "strict": int(r[2])} for i, r in enumerate(ROWS)]
    with open(os.path.join(out_dir, "rows.json"), "w") as f:
        json.dump({"n_vars": NV, "rows": rows_out}, f, separators=(",", ":"))
    meta = {"params": {"N": N, "G1_LOW": fr_str(G1_LOW), "B_HIGH": fr_str(B_HIGH), "LAM_LO": fr_str(LAM_LO),
                       "LAM_HI": fr_str(LAM_HI), "ORDER": ORDER, "BGROUP": BGROUP, "L2EARLY": int(L2EARLY),
                       "REFLECT": int(REFLECT), "SCORE": SCORE, "CERT_DEN": CERT_DEN, "WITNESS": int(WITNESS),
                       "REUSE": int(REUSE), "SPLIT": SPLIT},
            "counts": {"internal_nodes": counts["nodes"], "certificates": counts["certs"],
                       "distinct_certificates": len(distinct), "leaves": counts["leaves"]},
            "vars": var_names(), "lb": ["0/1"] * NV, "ub": [fr_str(u) for u in UB],
            "structures": [[t[0], t[1], t[2]] for t in STRUCTS[0]],
            "base": base_order, "reflection_row": refl, "tree": body}
    with open(os.path.join(out_dir, "tree.json"), "w") as f:
        json.dump(meta, f, separators=(",", ":"))
    print(f"export: {meta['counts']}, rows {len(ROWS)}", flush=True)


def main() -> None:
    t_start = time.time()
    init_worker()
    print(f"n {N}, g1 >= {G1_LOW}, beta <= {B_HIGH}, Lambda in [{LAM_LO}, {LAM_HI}], mode {MODE}, ORDER {ORDER}, "
          f"BGROUP {BGROUP}, L2EARLY {int(L2EARLY)}, REFLECT {int(REFLECT)}, WITNESS {int(WITNESS)}, "
          f"REUSE {int(REUSE)}, SCORE {SCORE}, CERT_DEN {CERT_DEN}, SPLIT {SPLIT}, base rows {len(BASE_IDS)}", flush=True)
    root = tuple((None, None, None, None, None) for _ in range(N))
    frontier: list = []
    certs: dict = {}
    tree = search(root, {}, [], 0, certs, frontier)
    total = dict(STATS)
    if os.environ.get("TASKS"):
        frontier = [frontier[int(v)] for v in os.environ["TASKS"].split(",")]
    print(f"main: {total}, tasks {len(frontier)}", flush=True)
    subtrees = {}
    with Pool(WORKERS, initializer=init_worker) as pool:
        for k, (st, cs, dt, sub) in enumerate(pool.imap(run_task, frontier)):
            subtrees[k] = sub
            for key in STATS_KEYS:
                total[key] += st[key]
            certs.update(cs)
            if st["lp"] > 20000 or st["leaves_open"]:
                print(f"task: {st}, {dt:.0f} s", flush=True)
    total["distinct"] = len(certs)
    total["distinct_nnz"] = sum(v[0] for v in certs.values())
    total["distinct_digits"] = sum(v[1] for v in certs.values())
    total["distinct_arc"] = sum(v[2] for v in certs.values())
    total["distinct_arc_nnz"] = sum(v[0] for v in certs.values() if v[2])
    total["wall_s"] = round(time.time() - t_start)
    print(f"done: {total}", flush=True)
    if EXPORT:
        export_files(fill_tasks(tree, subtrees), EXPORT, total)
        print(f"exported to {EXPORT}", flush=True)


if __name__ == "__main__":
    main()
