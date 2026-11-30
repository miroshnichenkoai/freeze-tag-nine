"""Converts the exported nine-point tree (n9tree/export) into kernel-checked Lean entries for chordOptsT2 + tabs9.

Usage: python3 conv9.py <export dir> <Lean tables dir> <chord_exact.py> <out dir> <certs per theorem> <theorems per file>
Lean's node constraints are tabs9.base followed by the option rows along the path (ChordTab2.lean); certificates
are remapped by row content (rows multiplied by 10000) to the first position of that row in this list. For every
option the Lean option rows are checked against the export: they lie in the node's rows plus the option's adds,
and they contain the adds.
"""
import importlib.util
import json
import math
import sys
from fractions import Fraction as Fr
from pathlib import Path

import parse_tables

EXP, TDIR, SRC, OUT, LIM, TPF = Path(sys.argv[1]), sys.argv[2], sys.argv[3], Path(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
sys.argv = ["chord_exact.py", "9", "9/100", "747/1000", "14142/5000", "4", "exact", "20", "1"]
spec = importlib.util.spec_from_file_location("chord_exact", SRC)
ce = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ce)
T = parse_tables.load(TDIR)
tree = json.load(open(EXP / "tree.json"))
rows = json.load(open(EXP / "rows.json"))["rows"]
STRUCTS = tree["structures"]


def key_of_export(r) -> tuple:
    coef = []
    for v, c in r["coef"]:
        x = Fr(c) * 10000
        assert x.denominator == 1
        coef.append((v, int(x)))
    k = Fr(r["const"]) * 10000
    assert k.denominator == 1
    return (tuple(coef), int(k), r["strict"])


def key_of_ce(row) -> tuple:
    coef, const, strict = row
    out = []
    for v in sorted(coef):
        x = coef[v] * 10000
        assert x.denominator == 1
        if x != 0:
            out.append((v, int(x)))
    k = const * 10000
    assert k.denominator == 1
    return (tuple(out), int(k), 1 if strict else 0)


RK = [key_of_export(r) for r in rows]
base = [tuple(r) for r in T["base"]]
assert {RK[i] for i in tree["base"]} == set(base), "base contents differ"
stats = {"certs": 0, "entries": 0, "checked_opts": 0}


def lean_option_rows(var, opt_pos, st):
    kind, i = var[0], var[1]
    p = st[i]
    if kind == "b":
        return T["grows"][i][opt_pos]
    if kind == "s":
        return T["srows"][i][T["groups"][i][p["b"]][opt_pos]]
    if kind == "J":
        return T["jrows"][i][p["s"]][opt_pos]
    jw = p["jws"][var[2]]
    return T["srv"][i][p["s"]][jw][opt_pos]


def hint_of(var):
    i = var[1]
    return 16 * i + {"b": 0, "s": 1, "J": 2}.get(var[0], 3 + (var[2] if var[0] == "k" else 0))


def apply(st, var, opt_pos, opt_val):
    st = [dict(p) for p in st]
    p = st[var[1]]
    if var[0] == "b":
        p["b"] = opt_val
    elif var[0] == "s":
        p["s"] = opt_val
    elif var[0] == "J":
        p["J"] = opt_val
        side, r, m = STRUCTS[p["s"]]
        p["jws"] = [0] if r == 0 else list(range(opt_val))
    return st


def cert_lean(cert, first):
    fr = [(first[RK[rid]], Fr(m)) for rid, m in cert]
    scale = math.lcm(*(f.denominator for _, f in fr))
    return [(i, int(f * scale)) for i, f in fr]


entries = []   # (path, tokens, certs, is_leaf)


def walk(node, path, cons_keys, first, setkeys, st):
    """Emit tokens of this subtree; returns (tokens, certs, has_leaf)."""
    var = node["var"]
    h = hint_of(var)
    toks, nc, leafy = [("b", h)], 0, False
    kids_info = []
    for pos, (kid, adds, oval) in enumerate(zip(node["kids"], node["adds"], node["opts"])):
        orows = [tuple(r) for r in lean_option_rows(var, pos, st)]
        addk = {RK[a] for a in adds}
        assert set(orows) <= setkeys | addk, f"option rows outside the export row set at {path} {var} {pos}"
        assert addk <= set(orows) | setkeys, f"adds not in Lean rows at {path} {var} {pos}"
        stats["checked_opts"] += 1
        ckeys = cons_keys + orows
        cfirst = dict(first)
        for idx in range(len(cons_keys), len(ckeys)):
            cfirst.setdefault(ckeys[idx], idx)
        cpath = path + [(h, pos)]
        cst = apply(st, var, pos, oval)
        if "cert" in kid:
            t = [("c", cert_lean(kid["cert"], cfirst))]
            kids_info.append((cpath, t, 1, False))
        elif "leaf" in kid:
            lf = kid["leaf"]
            l2 = [key_of_ce(r) for r in ce.full_order_constraints(lf["order"])]
            lfirst = dict(cfirst)
            for idx, k in enumerate(l2):
                lfirst.setdefault(k, len(ckeys) + idx)
            assert {RK[a] for a in lf["l2"]} <= set(l2) | set(ckeys)
            t = [("b", 0), ("c", cert_lean(lf["cert"], lfirst))]
            kids_info.append((cpath, t, 1, True))
        else:
            t, c, lfy = walk(kid, cpath, ckeys, cfirst, setkeys | set(orows), cst)
            kids_info.append((cpath, t, c, lfy))
    for cpath, t, c, lfy in kids_info:
        toks += t
        nc += c
        leafy |= lfy
    node["_kids_info"] = kids_info
    return toks, nc, leafy


def cut(node_info):
    """node_info = (path, tokens, certs, has_leaf, kids_info or None)."""


root = tree["tree"]
st0 = [{"b": None, "s": None, "J": None, "jws": []} for _ in range(9)]
first0 = {}
for idx, k in enumerate(base):
    first0.setdefault(k, idx)
rtoks, rcerts, rleaf = walk(root, [], base, first0, set(base), st0)
print("root tokens", len(rtoks), "certs", rcerts, "options checked", stats["checked_opts"])

internal_hints = []


def collect(node, path, toks, certs, leafy):
    """Cut: a subtree becomes an entry if it has at most LIM certs and no level-2 leaf; leaves become entries."""
    if certs <= LIM and not leafy:
        entries.append((path, toks, certs, False))
        return
    internal_hints.append((path, hint_of(node["var"])))
    for (cpath, t, c, lfy), kid in zip(node["_kids_info"], node["kids"]):
        if "cert" in kid:
            entries.append((cpath, t, 1, False))
        elif "leaf" in kid:
            entries.append((cpath, t, 1, True))
        else:
            collect(kid, cpath, t, c, lfy)


collect(root, [], rtoks, rcerts, rleaf)
print("entries", len(entries), "leaf entries", sum(1 for e in entries if e[3]), "internal", len(internal_hints))


def tok_lean(t):
    return f"HTok.branch {t[1]}" if t[0] == "b" else "HTok.cert [" + ", ".join(f"({i}, {m})" for i, m in t[1]) + "]"


def path_lean(p):
    return "[" + ", ".join(f"({h}, {j})" for h, j in p) + "]"


groups, cur, size = [], [], 0
for e in entries:
    if e[3]:
        groups.append([e]); continue
    if cur and size + e[2] > LIM:
        groups.append(cur); cur, size = [], 0
    cur.append(e); size += e[2]
if cur:
    groups.append(cur)
files = [groups[k:k + TPF] for k in range(0, len(groups), TPF)]
OUT.mkdir(exist_ok=True)
names = []
for fi, fg in enumerate(files):
    body = []
    for gi, g in enumerate(fg):
        nm = f"E9_{fi}_{gi}"
        names.append((fi, nm))
        lst = ",\n".join(f"({path_lean(p)}, [{', '.join(tok_lean(t) for t in toks)}])" for p, toks, _, _ in g)
        body.append(f"""def {nm} : List (List (Nat × Nat) × List HTok) := [
{lst}]

theorem {nm}_ok : entriesOkHS (chordOptsT2 P9 tabs9) (ub P9) 120 tabs9.base {nm} = true := by
  decide +kernel
""")
    (OUT / f"C9F{fi}.lean").write_text("import FreezeTag.T9All\n\nnamespace FreezeTag.Chord.T9\nopen FreezeTag.Lin\n\nset_option maxRecDepth 100000\n\n" + "\n".join(body) + "\nend FreezeTag.Chord.T9\n")
imports = "\n".join(f"import FreezeTag.C9F{fi}" for fi in range(len(files)))
allE = " ++ ".join(nm for _, nm in names)
oks = ", ".join(f"{nm}_ok" for _, nm in names)
hints = ",\n".join(f"({path_lean(p)}, {h})" for p, h in internal_hints)
(OUT / "C9Main.lean").write_text(f"""{imports}

/-! The nine-point chord search, checked by the kernel in {len(names)} pieces, and the cover of its tree. -/

namespace FreezeTag.Chord.T9
open FreezeTag.Lin

set_option maxRecDepth 200000

def E9All : List (List (Nat × Nat) × List HTok) := {allE}

def hintTable9 : List (List (Nat × Nat) × Nat) := [
{hints}]

def hint9 (path : List (Nat × Nat)) : Nat := ((hintTable9.find? (fun e => e.1 == path)).map (·.2)).getD 0

theorem E9All_ok : entriesOkHS (chordOptsT2 P9 tabs9) (ub P9) 120 tabs9.base E9All = true := by
  simp only [E9All, entriesOkHS_append, {oks}, Bool.and_self]

theorem E9_cover : coversHS (chordOptsT2 P9 tabs9) (E9All.map Prod.fst) hint9 120 [] = true := by
  decide +kernel

end FreezeTag.Chord.T9
""")
print("files", len(files), "theorems", len(names))
