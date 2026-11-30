"""Splits the Arc8 plan by the root option: one part module per root child, built on the existing chunk modules.

Usage: python3 gen_parts.py <problem.json> <tokens.json> <out dir> <tag> <certs per chunk (as used)>
Recomputes the cut and the chunk assignment of plan_write.py (deterministic), then writes <tag>Part<j>.lean for every
root option j and a new <tag>.lean that dispatches on j.
"""
import json
import sys
from pathlib import Path

prob, toks = json.load(open(sys.argv[1])), json.load(open(sys.argv[2]))
OUT, TAG, LIMIT = Path(sys.argv[3]), sys.argv[4], int(sys.argv[5])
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
assert all(len(p) >= 1 for p, _ in entries), "root is an entry"
nroot = NOPT[0]
for j in range(nroot):
    chunks = sorted({c for (p, _), c in zip(entries, chunk_of) if p[0] == j})
    imports = "\n".join(f"import FreezeTag.{TAG}Chunk{c}" for c in chunks)
    allE = " ++ ".join(f"{TAG}E{c}" for c in chunks)
    oks = ", ".join(f"{TAG}E{c}_ok" for c in chunks)
    (OUT / f"{TAG}Part{j}.lean").write_text(f"""import FreezeTag.LinCheckAt
{imports}

namespace FreezeTag.Arc

open FreezeTag.Lin

def {TAG}Q{j} : List (List Nat × List Tok) := ({allE}).filter (fun e => e.1.head? == some {j})

theorem {TAG}Q{j}_cover : covers (badSides {TAG}P) ({TAG}Q{j}.map Prod.fst) {N} {N - 1} [{j}] = true := by
  decide +kernel

theorem {TAG}Q{j}_ok : entriesOk (badSides {TAG}P) (ub {TAG}P) {N} (base {TAG}P) {TAG}Q{j} = true :=
  entriesOk_filter _ _ _ _ _ _ (by simp only [entriesOk_append, {oks}, Bool.and_self])

theorem {TAG}Part{j} (x : ℕ → ℝ) (hbox : InBox (ub {TAG}P) x)
    (hx : AllHold (nodeCons (badSides {TAG}P) (base {TAG}P) [{j}]) x)
    (hlev : ∀ l, 1 ≤ l → l < {N} → ∃ o ∈ badSides {TAG}P l, AllHold o x) : False :=
  refute_at _ _ {N} _ _ {TAG}Q{j}_ok x hbox {N - 1} [{j}] {TAG}Q{j}_cover hx (by simp)
    (fun l h1 h2 => hlev l (by simpa using h1) h2)

end FreezeTag.Arc
""")
imports = "\n".join(f"import FreezeTag.{TAG}Part{j}" for j in range(nroot))
cases = "\n".join(f"  | {j}, _ => exact {TAG}Part{j} x hbox hx hlev" for j in range(nroot))
(OUT / f"{TAG}.lean").write_text(f"""{imports}

/-! The arc search `{TAG}`, checked by the kernel branch by branch: one part per option of point 0. -/

namespace FreezeTag.Arc

open FreezeTag.Lin

theorem {TAG}_len0 : (badSides {TAG}P 0).length = {nroot} := by
  decide +kernel

/-- No arc data satisfy the base system and a bad-side system at every point. -/
theorem {TAG}_refute (x : ℕ → ℝ) (hbox : InBox (ub {TAG}P) x) (hbase : AllHold (base {TAG}P) x)
    (hopts : ∀ j < {N}, ∃ o ∈ badSides {TAG}P j, AllHold o x) : False := by
  obtain ⟨o, ho, hox⟩ := hopts 0 (by norm_num)
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ho
  have hx : AllHold (nodeCons (badSides {TAG}P) (base {TAG}P) [j]) x := by
    rw [nodeCons_single _ _ hj]
    intro r hr
    rcases List.mem_append.mp hr with h | h
    · exact hbase r h
    · exact hox r h
  have hlev : ∀ l, 1 ≤ l → l < {N} → ∃ o ∈ badSides {TAG}P l, AllHold o x := fun l _ hl => hopts l hl
  have hj' : j < {nroot} := {TAG}_len0 ▸ hj
  clear hox ho hj
  match j, hj', hx with
{cases}
  | _ + {nroot}, h, _ => exact absurd h (by omega)

end FreezeTag.Arc
""")
print(f"{nroot} parts written; chunks per part max {max(len({c for (p, _), c in zip(entries, chunk_of) if p[0] == j}) for j in range(nroot))}")
