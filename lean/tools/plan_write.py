"""Splits a token stream (from tok_search.py) into kernel-checked chunk files and writes the main file.

Usage: python3 plan_write.py <problem.json> <tokens.json> <out dir> <tag> <params Lean term> <certs per chunk>
Writes <out dir>/<tag>Params.lean, <tag>Chunk<k>.lean (Mathlib-free, `decide +kernel`) and <tag>.lean (Mathlib,
the cover check and the refutation theorem).
"""
import json
import sys
from pathlib import Path

prob = json.load(open(sys.argv[1]))
toks = json.load(open(sys.argv[2]))
OUT, TAG, PARAMS, LIMIT = Path(sys.argv[3]), sys.argv[4], sys.argv[5], int(sys.argv[6])
N, NOPT = prob["n"], [len(o) for o in prob["opts"]]


def parse(pos: int, level: int):
    """Returns (node, next position); node = ("c", tokens) or ("s", children)."""
    t = toks[pos]
    if t[0] == "c":
        return ("c", [t]), pos + 1
    kids = []
    pos += 1
    for _ in range(NOPT[level]):
        kid, pos = parse(pos, level + 1)
        kids.append(kid)
    return ("s", kids), pos


def flat(node) -> list:
    if node[0] == "c":
        return node[1]
    return [["s"]] + [t for k in node[1] for t in flat(k)]


def ncert(node) -> int:
    return 1 if node[0] == "c" else sum(ncert(k) for k in node[1])


sys.setrecursionlimit(100000)
root, end = parse(0, 0)
assert end == len(toks), (end, len(toks))
entries = []


def cut(node, path):
    if ncert(node) <= LIMIT or node[0] == "c":
        entries.append((path, flat(node), ncert(node)))
    else:
        for j, kid in enumerate(node[1]):
            cut(kid, path + [j])


cut(root, [])
chunks, cur, size = [], [], 0
for e in entries:
    if cur and size + e[2] > LIMIT:
        chunks.append(cur); cur, size = [], 0
    cur.append(e); size += e[2]
if cur:
    chunks.append(cur)


def tok_lean(t) -> str:
    return "Tok.split" if t[0] == "s" else "Tok.cert [" + ", ".join(f"({i}, {m})" for i, m in t[1]) + "]"


NS = "FreezeTag.Arc"
(OUT / f"{TAG}Params.lean").write_text(f"""import FreezeTag.ArcGen

namespace {NS}

def {TAG}P : Params := {PARAMS}

end {NS}
""")
for k, ch in enumerate(chunks):
    body = ",\n".join("([" + ", ".join(map(str, path)) + "], [" + ", ".join(tok_lean(t) for t in tl) + "])" for path, tl, _ in ch)
    (OUT / f"{TAG}Chunk{k}.lean").write_text(f"""import FreezeTag.{TAG}Params

namespace {NS}

open FreezeTag.Lin

def {TAG}E{k} : List (List Nat × List Tok) := [
{body}]

theorem {TAG}E{k}_ok : entriesOk (badSides {TAG}P) (ub {TAG}P) {N} (base {TAG}P) {TAG}E{k} = true := by
  decide +kernel

end {NS}
""")
names = [f"{TAG}E{k}" for k in range(len(chunks))]
imports = "\n".join(f"import FreezeTag.{TAG}Chunk{k}" for k in range(len(chunks)))
allE = " ++ ".join(names)
oks = ", ".join(f"{n}_ok" for n in names)
(OUT / f"{TAG}.lean").write_text(f"""import FreezeTag.LinCheck
{imports}

/-! The arc search `{TAG}`, split into {len(chunks)} kernel-checked chunks. -/

namespace {NS}

open FreezeTag.Lin

def {TAG}All : List (List Nat × List Tok) := {allE}

theorem {TAG}_cover : covers (badSides {TAG}P) ({TAG}All.map Prod.fst) {N} {N} [] = true := by
  decide +kernel

theorem {TAG}_entries : entriesOk (badSides {TAG}P) (ub {TAG}P) {N} (base {TAG}P) {TAG}All = true := by
  simp only [{TAG}All, entriesOk_append, {oks}, Bool.and_self]

/-- No arc data satisfy the base system and a bad-side system at every point. -/
theorem {TAG}_refute (x : ℕ → ℝ) (hbox : InBox (ub {TAG}P) x) (hbase : AllHold (base {TAG}P) x)
    (hopts : ∀ j < {N}, ∃ o ∈ badSides {TAG}P j, AllHold o x) : False :=
  refute_plan _ _ _ _ _ {TAG}_entries {TAG}_cover x hbox hbase hopts

end {NS}
""")
print(f"{len(entries)} entries in {len(chunks)} chunks, certificates {sum(e[2] for e in entries)}")
