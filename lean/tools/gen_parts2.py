"""Splits the big root branches of the Arc8 plan one level deeper (sub-parts by the option of point 1).

Usage: python3 gen_parts2.py <problem.json> <tokens.json> <out dir> <tag> <certs per chunk> <entries threshold> <k per file>
For every root option j with more than <threshold> entries, rewrites <tag>Part<j>.lean as a dispatcher on the
option k of point 1 and writes <tag>Sub<j>_<g>.lean with the theorems <tag>Part<j>_<k> for the k of group g.
"""
import json
import sys
from pathlib import Path

prob, toks = json.load(open(sys.argv[1])), json.load(open(sys.argv[2]))
OUT, TAG, LIMIT, THR, KPF = Path(sys.argv[3]), sys.argv[4], int(sys.argv[5]), int(sys.argv[6]), int(sys.argv[7])
N, NOPT = prob["n"], [len(o) for o in prob["opts"]]
sys.setrecursionlimit(100000)


def parse(pos, level):
    t = toks[pos]
    if t[0] == "c":
        return ("c", [t]), pos + 1
    kids, pos = [], pos + 1
    for _ in range(NOPT[level]):
        kid, pos = parse(pos, level + 1)
        kids.append(kid)
    return ("s", kids), pos


def ncert(node):
    return 1 if node[0] == "c" else sum(ncert(k) for k in node[1])


root, _ = parse(0, 0)
entries = []


def cut(node, path):
    if ncert(node) <= LIMIT or node[0] == "c":
        entries.append((path, ncert(node)))
    else:
        for j, kid in enumerate(node[1]):
            cut(kid, path + [j])


cut(root, [])
chunk_of, k, size = [], 0, 0
for e in entries:
    if chunk_of and size + e[1] > LIMIT:
        k, size = k + 1, 0
    chunk_of.append(k)
    size += e[1]
counts = {}
for p, _ in entries:
    counts[p[0]] = counts.get(p[0], 0) + 1
big = [j for j, c in counts.items() if c > THR]
n1 = NOPT[1]
for j in big:
    assert all(len(p) >= 2 for p, _ in entries if p[0] == j), f"branch {j} has an entry at depth 1"
    groups = [list(range(g, min(g + KPF, n1))) for g in range(0, n1, KPF)]
    for gi, ks in enumerate(groups):
        chunks = sorted({c for (p, _), c in zip(entries, chunk_of) if p[0] == j and p[1] in ks})
        imports = "\n".join(f"import FreezeTag.{TAG}Chunk{c}" for c in chunks)
        body = []
        for kk in ks:
            cs = sorted({c for (p, _), c in zip(entries, chunk_of) if p[0] == j and p[1] == kk})
            allE = " ++ ".join(f"{TAG}E{c}" for c in cs)
            oks = ", ".join(f"{TAG}E{c}_ok" for c in cs)
            body.append(f"""def {TAG}Q{j}_{kk} : List (List Nat × List Tok) := ({allE}).filter (fun e => e.1.take 2 == [{j}, {kk}])

theorem {TAG}Q{j}_{kk}_cover : covers (badSides {TAG}P) ({TAG}Q{j}_{kk}.map Prod.fst) {N} {N - 2} [{j}, {kk}] = true := by
  decide +kernel

theorem {TAG}Q{j}_{kk}_ok : entriesOk (badSides {TAG}P) (ub {TAG}P) {N} (base {TAG}P) {TAG}Q{j}_{kk} = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, {oks}, Bool.and_self])

theorem {TAG}Part{j}_{kk} (x : ℕ → ℝ) (hbox : InBox (ub {TAG}P) x)
    (hx : AllHold (nodeCons (badSides {TAG}P) (base {TAG}P) [{j}, {kk}]) x)
    (hlev : ∀ l, 2 ≤ l → l < {N} → ∃ o ∈ badSides {TAG}P l, AllHold o x) : False :=
  refute_at _ _ {N} _ _ {TAG}Q{j}_{kk}_ok x hbox {N - 2} [{j}, {kk}] {TAG}Q{j}_{kk}_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)
""")
        (OUT / f"{TAG}Sub{j}_{gi}.lean").write_text(f"""import FreezeTag.LinCheckAt2
{imports}

namespace FreezeTag.Arc

open FreezeTag.Lin

""" + "\n".join(body) + "\nend FreezeTag.Arc\n")
    imports = "\n".join(f"import FreezeTag.{TAG}Sub{j}_{gi}" for gi in range(len(groups)))
    cases = "\n".join(f"  | {kk}, _, _ => exact {TAG}Part{j}_{kk} x hbox hx2 hlev2" for kk in range(n1))
    (OUT / f"{TAG}Part{j}.lean").write_text(f"""{imports}

namespace FreezeTag.Arc

open FreezeTag.Lin

theorem {TAG}Part{j} (x : ℕ → ℝ) (hbox : InBox (ub {TAG}P) x)
    (hx : AllHold (nodeCons (badSides {TAG}P) (base {TAG}P) [{j}]) x)
    (hlev : ∀ l, 1 ≤ l → l < {N} → ∃ o ∈ badSides {TAG}P l, AllHold o x) : False := by
  obtain ⟨o, ho, hox⟩ := hlev 1 le_rfl (by norm_num)
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ho
  have hlen : (badSides {TAG}P 1).length = {n1} := by decide +kernel
  have hlev2 : ∀ l, 2 ≤ l → l < {N} → ∃ o ∈ badSides {TAG}P l, AllHold o x := fun l h1 h2 => hlev l (by omega) h2
  have hk' : k < {n1} := hlen ▸ hk
  have hx2 : AllHold (nodeCons (badSides {TAG}P) (base {TAG}P) [{j}, k]) x :=
    allHold_child (badSides {TAG}P) (base {TAG}P) [{j}] (by simpa using hk) hx (by simpa using hox)
  clear hox ho hk
  match k, hk', hx2 with
{cases}
  | _ + {n1}, h, _ => exact absurd h (by omega)

end FreezeTag.Arc
""")
print("big branches", big, "groups per branch", (n1 + KPF - 1) // KPF)
