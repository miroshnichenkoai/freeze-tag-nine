"""Compares combOrder and fullOrderRows of ChordGen.lean with chord_exact.py on chosen sides of random configurations."""
import importlib.util
import json
import random
import subprocess
import sys

SRC = sys.argv[1]
sys.argv = ["chord_exact.py", "9", "9/100", "747/1000", "14142/5000", "284/100", "exact", "20", "1"]
spec = importlib.util.spec_from_file_location("chord_exact", SRC)
ce = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ce)
N = 9
random.seed(5)
batches = []
for trial in range(12):
    g = [random.uniform(0.2, 1.5) for _ in range(N)]
    L = sum(g) / 2
    lam = L - random.uniform(0.1, 0.7)
    chosen = []
    for i in range(N):
        side = random.randint(0, 1)
        if side == 0:
            offs = [sum(g[(i + q) % N] for q in range(k)) for k in range(1, N)]
        else:
            offs = [sum(g[(i - q) % N] for q in range(1, k + 1)) for k in range(1, N)]
        r = sum(1 for o in offs if o < lam)
        bm = sum(1 for o in offs if o < L)
        chosen.append((side, r, bm - r))
    batches.append(chosen)
args = " ".join(" ".join(f"{s} {r} {m}" for s, r, m in ch) for ch in batches)
open("chosen.txt", "w").write("\n".join(" ".join(f"{s} {r} {m}" for s, r, m in ch) for ch in batches) + "\n")
print("wrote chosen.txt")
