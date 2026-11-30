"""Compares the rows of FreezeTag/ChordGen.lean (dumped) with checks/chord_exact.py, row by row."""
import importlib.util
import json
import sys
from fractions import Fraction as Fr

SRC = sys.argv[1]
sys.argv = ["chord_exact.py", "9", "9/100", "747/1000", "14142/5000", "284/100", "exact", "20", "1"]
spec = importlib.util.spec_from_file_location("chord_exact", SRC)
ce = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ce)
lean = json.load(open("chord_dump.json"))


def py_dense(row):
    coef, const, strict = row
    v = [0] * ce.NV
    for k, c in coef.items():
        v[k] = int(c * 10000)
        assert c * 10000 == v[k]
    assert const * 10000 == int(const * 10000)
    return v, int(const * 10000), 1 if strict else 0


def lean_dense(row):
    coef, const, strict = row
    return coef + [0] * (ce.NV - len(coef)), const, strict


def compare(name, prows, lrows):
    if len(prows) != len(lrows):
        print(f"{name}: length {len(prows)} vs {len(lrows)}")
        return False
    for k, (a, b) in enumerate(zip(prows, lrows)):
        if py_dense(a) != lean_dense(b):
            print(f"{name}: row {k} differs: {py_dense(a)} vs {lean_dense(b)}")
            return False
    print(f"{name}: {len(prows)} rows identical")
    return True


ok = compare("base", ce.base_constraints(), lean["base"])
ps = ce.side_structures(0)
ls = lean["structs"]
ok &= len(ps) == len(ls)
for k, (a, b) in enumerate(zip(ps, ls)):
    side, r, m, A, W, cons = a
    if (side, r, m) != (b["side"], b["r"], b["m"]):
        print("structure header differs", k); ok = False; break
    ok &= compare(f"struct {k} (side {side}, r {r}, m {m})", cons, b["rows"]) if k < 3 or k % 17 == 0 else all(py_dense(x) == lean_dense(y) for x, y in zip(cons, b["rows"])) and len(cons) == len(b["rows"])
print("ALL IDENTICAL" if ok else "MISMATCH")
