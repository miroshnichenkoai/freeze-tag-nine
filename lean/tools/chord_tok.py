"""Token streams (HTok) for the chord search of chord_exact.py, matching FreezeTag/ChordOpts.lean.

Usage: python3 chord_tok.py <chord_exact.py> <out.json> <tasks> <chord_exact args: 9 G1 B LO HI exact 20 1>
For each task (structure index of point 0) writes (path [(0, task)], tree), tree = ["c", cert] | ["b", hint, kids]. Points are taken in the
order 0..8 (hint = point index at a point boundary, 0 elsewhere). Rows are those of chord_exact.py (identical to the
Lean generator up to the factor 10000), so certificate multipliers carry over.
"""
import importlib.util
import json
import math
import sys
from fractions import Fraction as Fr

SRC, OUT, TASKS = sys.argv[1], sys.argv[2], [int(t) for t in sys.argv[3].split(",")]
sys.argv = ["chord_exact.py"] + sys.argv[4:]
spec = importlib.util.spec_from_file_location("chord_exact", SRC)
ce = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ce)
ce.init_worker()
N = ce.N
stats = {"cert": 0, "lp": 0}


def cert_of(cons):
    stats["lp"] += 1
    val, y = ce.float_dual(cons)
    if val > 1e-7:
        return None
    for lim in (None, 10**3, 10**6, 10**9):
        fr = [Fr(max(v, 0.0)) if lim is None else Fr(max(v, 0.0)).limit_denominator(lim) for v in y]
        fr = [v if v > 0 else Fr(0) for v in fr]
        b = ce.dual_bound(cons, fr)
        if b is not None and b <= 0:
            pos = [(j, f) for j, f in enumerate(fr) if f > 0]
            scale = math.lcm(*(f.denominator for _, f in pos))
            return [[j, int(f * scale)] for j, f in pos]
    return None


def node(cons, kids, kont):
    """Child node: certificate, or continue with kont(cons, kids)."""
    c = cert_of(cons)
    if c is not None:
        stats["cert"] += 1
        kids.append(["c", c])
    else:
        kont(cons, kids)


def branch(kids, hint):
    """Append a branch node to kids and return its child list."""
    sub = []
    kids.append(["b", hint, sub])
    return sub


def point(i, chosen):
    def go(cons, toks):
        if i == N:
            order = ce.combinatorial_order(chosen)
            sub = branch(toks, 0)
            c = cert_of(cons + ce.full_order_constraints(order))
            if c is None:
                raise RuntimeError(f"open leaf {chosen}")
            stats["cert"] += 1
            sub.append(["c", c])
            return
        sub = branch(toks, i)
        for side, r, m, A, W, scons in ce.STRUCTS[i]:
            node(cons + scons, sub, structure(i, chosen + [(side, r, m)], A, W))
    return go


def structure(i, chosen, A, W):
    def go(cons, toks):
        m = len(W)
        ta, T = ce.walker_times(i, A, W)
        js = [m] if not A else list(range(1, m + 1))
        sub = branch(toks, 0)
        for J in js:
            jws = [0] if not A else list(range(0, J))
            node(cons + [ce.ge(T[J], ce.K_F, True)], sub, splits(i, chosen, A, W, ta, jws, 0))
    return go


def splits(i, chosen, A, W, ta, jws, pos):
    def go(cons, toks):
        if pos == len(jws):
            point(i + 1, chosen)(cons, toks)
            return
        jw = jws[pos]
        sub = branch(toks, 0)
        for k0 in range(jw - 1, len(W)):
            node(cons + ce.server_late(i, A, W, ta, jw, k0), sub, splits(i, chosen, A, W, ta, jws, pos + 1))
    return go


entries = []
for t in TASKS:
    side, r, m, A, W, scons = ce.STRUCTS[0][t]
    kids = []
    node(ce.BASE + scons, kids, structure(0, [(side, r, m)], A, W))
    entries.append([[[0, t]], kids[0]])
    print(f"task {t}: {stats}", file=sys.stderr, flush=True)
json.dump(entries, open(OUT, "w"))
