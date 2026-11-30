"""Writes the cover of the nine-point plan as a tree of theorems: small subtrees by decide, big ones from children.

Run in ~/lean-research/FreezeTag after C9F*.lean and C9Cover.lean (hint table) exist. Writes C9CovDefs.lean,
C9Cov<k>.lean (the decide theorems) and C9CovTop.lean (the combination theorems, ending with cov_root).
"""
import re
import glob

paths = []
for f in sorted(glob.glob("C9F*.lean"), key=lambda x: int(re.search(r"(\d+)", x).group(1))):
    s = open(f).read()
    for m in re.finditer(r"^\((\[[^\]]*\]), \[HTok", s, re.M):
        paths.append(tuple(tuple(map(int, x)) for x in re.findall(r"\((\d+), (\d+)\)", m.group(1))))
src = open("C9Cover.lean").read()
hints = {}
block = src[src.index("def hintTable9"):src.index("def hint9")]
for m in re.finditer(r"^\((\[[^\]]*\]), (\d+)\)", block, re.M):
    hints[tuple(tuple(map(int, x)) for x in re.findall(r"\((\d+), (\d+)\)", m.group(1)))] = int(m.group(2))
pset = set(paths)
LIM = 60


def under(p):
    return [q for q in paths if q[:len(p)] == p]


def lean_path(p):
    return "[" + ", ".join(f"({h}, {j})" for h, j in p) + "]"


names, leaf_thms, comb_thms = {}, [], []


def emit(p):
    nm = ("cov_" + "_".join(f"{h}x{j}" for h, j in p)) if p else "cov_root"
    names[p] = nm
    fuel = 120 - len(p)
    if p in pset or len(under(p)) <= LIM:
        leaf_thms.append(f"""theorem {nm} : coversHS (chordOptsT2 P9 tabs9) (E9Pre {lean_path(p)}) hint9 {fuel} {lean_path(p)} = true := by
  decide +kernel
""")
        return
    h = hints[p]
    js = sorted({q[len(p)][1] for q in under(p) if len(q) > len(p)})
    assert js == list(range(len(js))), (p, js)
    for j in js:
        emit(p + ((h, j),))
    cases = "\n".join(f"  · exact coversHS_mono _ _ (pre_sub _ _) _ _ {names[p + ((h, j),)]}" for j in js)
    comb_thms.append(f"""theorem {nm} : coversHS (chordOptsT2 P9 tabs9) (E9Pre {lean_path(p)}) hint9 {fuel} {lean_path(p)} = true := by
  have hh : hint9 {lean_path(p)} = {h} := by decide +kernel
  have hlen : (chordOptsT2 P9 tabs9 {lean_path(p)} (hint9 {lean_path(p)})).map List.length = some {len(js)} := by
    decide +kernel
  refine coversHS_of_len _ _ _ {fuel - 1} _ {len(js)} hlen (fun j hj => ?_)
  rw [hh]
  interval_cases j
{cases}
""")


emit(())
head = src[:src.index("def E9Sub")]
open("C9CovDefs.lean", "w").write(head + """def E9Pre (pre : List (Nat × Nat)) : List (List (Nat × Nat)) :=
  (E9All.map Prod.fst).filter (fun q => q.take pre.length == pre)

end FreezeTag.Chord.T9
""")
files = [leaf_thms[k:k + 8] for k in range(0, len(leaf_thms), 8)]
for fi, th in enumerate(files):
    open(f"C9Cov{fi}.lean", "w").write("import FreezeTag.C9CovDefs\n\nnamespace FreezeTag.Chord.T9\nopen FreezeTag.Lin\n\n"
                                       "set_option maxRecDepth 200000\n\n" + "\n".join(th) + "\nend FreezeTag.Chord.T9\n")
imports = "\n".join(f"import FreezeTag.C9Cov{fi}" for fi in range(len(files)))
open("C9CovTop.lean", "w").write(imports + """
import Mathlib.Tactic.IntervalCases

namespace FreezeTag.Chord.T9
open FreezeTag.Lin

set_option maxRecDepth 200000

/-- A prefix filter of the entries is contained in a shorter prefix filter. -/
theorem pre_sub (p : List (Nat × Nat)) (hj : Nat × Nat) :
    ∀ q, (E9Pre (p ++ [hj])).contains q = true → (E9Pre p).contains q = true := by
  intro q hq
  simp only [E9Pre, List.contains_iff_mem, List.mem_filter, beq_iff_eq] at hq ⊢
  refine ⟨hq.1, ?_⟩
  have h2 := hq.2
  have e1 : (p ++ [hj]).length = p.length + 1 := by simp
  rw [e1] at h2
  have e2 : q.take p.length = (q.take (p.length + 1)).take p.length := by
    rw [List.take_take]; congr 1; omega
  rw [e2, h2, List.take_left' (by simp)]

""" + "\n".join(comb_thms) + "\nend FreezeTag.Chord.T9\n")
print("leaf theorems", len(leaf_thms), "in", len(files), "files; combination theorems", len(comb_thms))
