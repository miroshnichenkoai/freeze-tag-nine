import importlib.util, json, sys
SRC = sys.argv[1]
sys.argv = ["chord_exact.py", "9", "9/100", "747/1000", "14142/5000", "284/100", "exact", "20", "1"]
spec = importlib.util.spec_from_file_location("chord_exact", SRC)
ce = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ce)
def dense(row, lean_row):
    coef, const, strict = row
    if lean_row:
        return coef + [0] * (ce.NV - len(coef)), const, strict
    v = [0] * ce.NV
    for k, c in coef.items():
        v[k] = int(c * 10000)
    return v, int(const * 10000), 1 if strict else 0
ok = True
for line, lj in zip(open("chosen.txt"), open("level2.jsonl")):
    nums = list(map(int, line.split()))
    chosen = [tuple(nums[3 * i:3 * i + 3]) for i in range(9)]
    lean = json.loads(lj)
    try:
        order = ce.combinatorial_order(chosen)
    except RuntimeError as err:
        order = None
    if order != lean["order"]:
        print("order differs", chosen, order, lean["order"]); ok = False; continue
    if order is None:
        continue
    p = [dense(r, False) for r in ce.full_order_constraints(order)]
    l = [dense(r, True) for r in lean["rows"]]
    if p != l:
        print("rows differ", len(p), len(l)); ok = False
    else:
        print(f"order {order[:6]}... level-2 rows identical: {len(p)}")
print("ALL IDENTICAL" if ok else "MISMATCH")
