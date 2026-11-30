"""Runs tasks of checks/chord_exact.py in one process and writes every certificate it accepts, with row counts.

Usage: python3 chord_export.py <path to chord_exact.py> <out.jsonl> <tasks comma-separated> <chord_exact args...>
Each line: {"rows": number of rows with positive multiplier, "nnz": nonzero coefficients in those rows,
"maxdig": digits of the largest integer after scaling}.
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
out = open(OUT, "w")


def certified_nonpositive(cons: list, y_float: list[float]) -> bool:
    for lim in (None, 10**3, 10**6, 10**9):
        y = [Fr(max(v, 0.0)) if lim is None else Fr(max(v, 0.0)).limit_denominator(lim) for v in y_float]
        y = [v if v > 0 else Fr(0) for v in y]
        b = ce.dual_bound(cons, y)
        if b is not None and b <= 0:
            rows = [(yj, c) for yj, c in zip(y, cons) if yj > 0]
            nnz = sum(len(c[0]) for _, c in rows)
            scale = math.lcm(*(yj.denominator for yj, _ in rows))
            maxdig = max(len(str(int(yj * scale))) for yj, _ in rows)
            out.write(json.dumps({"rows": len(rows), "nnz": nnz, "maxdig": maxdig, "lim": str(lim)}) + "\n")
            return True
    return False


ce.certified_nonpositive = certified_nonpositive
ce.init_worker()
for t in TASKS:
    print(ce.run_task(t).splitlines()[-1], flush=True)
out.close()
