"""Compares walker and server rows of ChordGen.lean with chord_exact.py for every structure of point 0."""
import importlib.util
import json
import sys

SRC = sys.argv[1]
sys.argv = ["chord_exact.py", "9", "9/100", "747/1000", "14142/5000", "284/100", "exact", "20", "1"]
spec = importlib.util.spec_from_file_location("chord_exact", SRC)
ce = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ce)
lean = json.load(open("chord_dump2.json"))


def dense(row, lean_row):
    if lean_row:
        coef, const, strict = row
        return coef + [0] * (ce.NV - len(coef)), const, strict
    coef, const, strict = row
    v = [0] * ce.NV
    for k, c in coef.items():
        v[k] = int(c * 10000)
    return v, int(const * 10000), 1 if strict else 0


ok, nrows = True, 0
for s, ls in zip(ce.side_structures(0), lean):
    side, r, m, A, W, _ = s
    ta, T = ce.walker_times(0, A, W)
    js = [m] if not A else list(range(1, m + 1))
    for J, lj in zip(js, ls["J"]):
        ok &= [dense(ce.ge(T[J], ce.K_F, True), False)] == [dense(x, True) for x in lj]; nrows += 1
    for jw in range(m):
        for t in range(m + 1):
            k0 = jw - 1 + t
            p = [dense(x, False) for x in ce.server_late(0, A, W, ta, jw, k0)]
            l = [dense(x, True) for x in ls["srv"][jw][t]]
            ok &= p == l; nrows += len(p)
print(f"compared {nrows} rows:", "ALL IDENTICAL" if ok else "MISMATCH")
