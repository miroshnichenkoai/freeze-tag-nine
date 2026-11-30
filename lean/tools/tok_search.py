"""Certificate search for a problem dumped by FreezeTag/ArcDump.lean; writes the token stream for Lin.run.

Usage: python3 tok_search.py <problem.json> <tokens.json>
A node with constraints cons gets the token cert(c) if a dual certificate c refutes cons (checked here exactly
with the same arithmetic as Lin.checkCert), otherwise split followed by its children, one per system of the
next point. Exits with 1 if some node at the last level has no certificate.
"""
import json
import math
import sys
from fractions import Fraction as Fr

import numpy as np
from scipy.optimize import linprog

prob = json.load(open(sys.argv[1]))
OUT = sys.argv[2]
N, UB, BASE, OPTS = prob["n"], prob["ub"], prob["base"], prob["opts"]
DIM = len(UB)
stats = {"cert": 0, "split": 0, "lp": 0}


def check_exact(cons: list, cert: list) -> bool:
    """Lin.checkCert: positive multiplier on a strict row, and k + sum max(c_i, 0) * ub_i <= 0."""
    c = [0] * DIM
    k = 0
    strict = False
    for i, m in cert:
        coef, const, s = cons[i]
        if len(coef) > DIM:
            return False
        for j, v in enumerate(coef):
            c[j] += m * v
        k += m * const
        strict = strict or (s == 1 and m > 0)
    return strict and k + sum(max(v, 0) * u for v, u in zip(c, UB)) <= 0


def find_cert(cons: list):
    stats["lp"] += 1
    m = len(cons)
    A = np.zeros((DIM, m))
    for j, (coef, _, _) in enumerate(cons):
        A[:len(coef), j] = coef
    cost = [float(c) for _, c, _ in cons] + [float(u) for u in UB]
    A_ub = np.hstack([A, -np.eye(DIM)])
    A_eq = np.array([[1.0 if s else 0.0 for _, _, s in cons] + [0.0] * DIM])
    res = linprog(c=cost, A_ub=A_ub, b_ub=np.zeros(DIM), A_eq=A_eq, b_eq=[1.0],
                  bounds=[(0, 1e4)] * m + [(0, None)] * DIM, method="highs")
    if res.status != 0 or res.fun > 1e-7:
        return None
    y = res.x[:m]
    for lim in (None, 10**3, 10**6, 10**9):
        fr = [Fr(max(v, 0.0)) if lim is None else Fr(max(v, 0.0)).limit_denominator(lim) for v in y]
        pos = [(j, f) for j, f in enumerate(fr) if f > 0]
        if not pos:
            continue
        scale = math.lcm(*(f.denominator for _, f in pos))
        cert = [(j, int(f * scale)) for j, f in pos]
        if check_exact(cons, cert):
            return cert
    return None


def node(level: int, cons: list, toks: list) -> None:
    cert = find_cert(cons) if level > 0 else None
    if cert is not None:
        stats["cert"] += 1
        toks.append(("cert", cert))
        return
    if level == N:
        print(f"no certificate at a leaf; stats {stats}", file=sys.stderr)
        sys.exit(1)
    stats["split"] += 1
    toks.append(("split", None))
    for o in OPTS[level]:
        node(level + 1, cons + o, toks)


sys.setrecursionlimit(10000)
toks = []
node(0, BASE, toks)
print(f"tokens {len(toks)}, certificates {stats['cert']}, splits {stats['split']}, LPs {stats['lp']}", file=sys.stderr)
json.dump([["s"] if t == "split" else ["c", c] for t, c in toks], open(OUT, "w"))
