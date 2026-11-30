"""Cuts nested chord trees (from chord_tok.py) into entries of at most LIMIT certificates and writes a Lean test file.

Usage: python3 htree_cut.py <trees.json> <limit> <max entries or 0> <out.lean> <tables header file>
"""
import json
import sys

trees, LIMIT, MAXE, OUT, HEAD = json.load(open(sys.argv[1])), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], sys.argv[5]


def ncert(t):
    return 1 if t[0] == "c" else sum(ncert(k) for k in t[2])


def flat(t):
    if t[0] == "c":
        return [t]
    out = [["b", t[1]]]
    for k in t[2]:
        out += flat(k)
    return out


entries = []


def cut(t, path):
    if t[0] == "c" or ncert(t) <= LIMIT:
        entries.append((path, flat(t), ncert(t)))
    else:
        for j, k in enumerate(t[2]):
            cut(k, path + [(t[1], j)])


for path, t in trees:
    cut(t, [tuple(p) for p in path])
big = sorted(entries, key=lambda e: -e[2])
sel = big[:MAXE] if MAXE else big
print("entries", len(entries), "selected certs", sum(e[2] for e in sel), "sizes", [e[2] for e in sel][:10])


def tok(t):
    return f"HTok.branch {t[1]}" if t[0] == "b" else "HTok.cert [" + ", ".join(f"({i}, {m})" for i, m in t[1]) + "]"


body = ",\n".join("([" + ", ".join(f"({h}, {j})" for h, j in path) + "], [" + ", ".join(tok(t) for t in toks) + "])"
                  for path, toks, _ in sel)
head = open(HEAD).read()
open(OUT, "w").write(head + f"""def cutE : List (List (Nat × Nat) × List HTok) := [
{body}]

theorem cutE_ok : entriesOkHS (chordOptsT PB12s tabsB12s) (ub PB12s) 120 tabsB12s.base cutE = true := by
  decide +kernel

end FreezeTag.Chord.T9
""")
