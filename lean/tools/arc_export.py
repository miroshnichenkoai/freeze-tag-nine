"""Runs checks/arc_exact.py and writes every rational dual certificate it accepts, in integer form.

Usage: python3 arc_export.py <path to arc_exact.py> <out.jsonl> <arc_exact arguments...>
Each output line is one certificate: a list of rows [coef ints (n + 1 of them), const int, strict 0/1, mult int],
only rows with a positive multiplier. Row j is the original constraint scaled by a positive integer, so it says
coef.x + const >= 0 (> 0 if strict); the certificate is valid iff some strict row has mult > 0 and
c + sum_k max(r_k, 0) * UB_k <= 0, where r = sum mult * coef and c = sum mult * const, UB = (8, ..., 8, 4).
"""
import importlib.util
import json
import math
import sys
from fractions import Fraction as Fr

SRC, OUT = sys.argv[1], sys.argv[2]
sys.argv = ["arc_exact.py"] + sys.argv[3:]
spec = importlib.util.spec_from_file_location("arc_exact", SRC)
arc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(arc)

out = open(OUT, "w")
count = 0


def integer_rows(cons: list, y: list[Fr]) -> list:
    rows = []
    for yj, (coef, const, strict) in zip(y, cons):
        if yj <= 0:
            continue
        d = math.lcm(*(c.denominator for c in coef), const.denominator)
        rows.append(([int(c * d) for c in coef], int(const * d), 1 if strict else 0, yj / d))
    scale = math.lcm(*(r[3].denominator for r in rows))
    return [[r[0], r[1], r[2], int(r[3] * scale)] for r in rows]


def certified_nonpositive(cons: list, y_float: list[float]) -> bool:
    global count
    for lim in (None, 10**3, 10**6, 10**9):
        y = [Fr(max(v, 0.0)) if lim is None else Fr(max(v, 0.0)).limit_denominator(lim) for v in y_float]
        b = arc.dual_bound(cons, y)
        if b is not None and b <= 0:
            out.write(json.dumps(integer_rows(cons, y)) + "\n")
            count += 1
            return True
    return False


arc.certified_nonpositive = certified_nonpositive
arc.main()
out.close()
print(f"certificates written: {count}", file=sys.stderr)
