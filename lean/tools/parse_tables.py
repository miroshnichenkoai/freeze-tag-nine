"""Reads the nine-point tables from the generated Lean files (T9P<i>, T9G<i>, T9BaseAll) into Python lists.

A sparse row ⟨[(k,c),...],const,strict⟩ becomes (tuple of (k, c), const, strict). `load(dir)` returns a dict with
base, info, srows, jrows, srv, groups, grows (indexed as in FreezeTag/ChordTab2.lean).
"""
import json
import re
from pathlib import Path


def lean_defs(text: str) -> dict:
    out = {}
    for m in re.finditer(r"^def (\w+) : [^\n]*?:= ", text, re.M):
        start = m.end()
        nxt = re.search(r"^def |^end ", text[start:], re.M)
        body = text[start:start + nxt.start()] if nxt else text[start:]
        js = body.replace("⟨", "[").replace("⟩", "]").replace("(", "[").replace(")", "]")
        js = re.sub(r"\btrue\b", "1", re.sub(r"\bfalse\b", "0", js))
        out[m.group(1)] = json.loads(js)
    return out


def to_row(r) -> tuple:
    return (tuple((k, c) for k, c in r[0]), r[1], r[2])


def load(d: str) -> dict:
    d = Path(d)
    T = {"info": [], "srows": [], "jrows": [], "srv": [], "groups": [], "grows": []}
    base = lean_defs((d / "T9BaseAll.lean").read_text())["baseAll"]
    T["base"] = [to_row(r) for r in base]
    for i in range(9):
        p = lean_defs((d / f"T9P{i}.lean").read_text())
        g = lean_defs((d / f"T9G{i}.lean").read_text())
        T["info"].append([tuple(x) for x in p[f"info{i}"]])
        T["srows"].append([[to_row(r) for r in rows] for rows in p[f"srows{i}"]])
        T["jrows"].append([[[to_row(r) for r in rows] for rows in js] for js in p[f"jrows{i}"]])
        T["srv"].append([[[[to_row(r) for r in rows] for rows in k0s] for k0s in jws] for jws in p[f"srv{i}"]])
        T["groups"].append(g[f"groups{i}"])
        T["grows"].append([[to_row(r) for r in rows] for rows in g[f"grows{i}"]])
    return T


if __name__ == "__main__":
    import sys
    T = load(sys.argv[1])
    print("base", len(T["base"]), "structs per point", [len(x) for x in T["srows"]],
          "group sizes p0", [len(g) for g in T["groups"][0]], "grows p0", [len(g) for g in T["grows"][0]])
