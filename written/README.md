# The written proof and its searches

This folder holds the parts of the written proof that the paper cites or relies on, copied unchanged from the
research repository `freeze-tag` at tag `boundary-n9` (commit `4120438`). None of it is needed for the Lean
theorem. Run every command below from this folder.

How the programs relate to the Lean proof:
- The searches here are the written proof's; the Lean plans come from separate untrusted searches in
  `lean/tools`: `tok_search.py` with `plan_write.py` for the arcs (on problems dumped by `ArcDump.lean`) and
  `chord_tree.py` with `conv9.py` for the chords. The Lean kernel checks every certificate they produce.
  `checks/chord_exact.py` is imported by `conv9.py` and `cmp_chord*.py` for its row generator, which Lean
  reproduces row by row (`chord_tok.py` also uses its LP and certificate functions); `arc_export.py` and
  `chord_export.py` only export or measure certificates of the written searches.
- Proposition G and Lemma B are proved in Lean separately, by kernel-checked polynomial boxes; the C box counts
  here (`g1_certify.c`, `beta_certify.c`) belong to the written proof only.
- The projection check, the true-margin run and the arc evaluator are numerical or evaluation tools with no
  formal counterpart.

## Files

- `proofs/projection.md`: the reduction from sets in weakly convex position to the boundary (Corollary 1.2 of the
  paper). Status: written, checked numerically (`checks/projection_check.py`), reviewed in three passes, not
  formalized.
- `proofs/disk_strategy.md`: the written notes behind the paper (lemmas, the arc and chord searches, Proposition G,
  Lemma B), the research log of `freeze-tag`. The paper names where its numbering differs from these notes. The
  notes also refer to files of that repository that are not copied here, for example the random and numerical
  checks (close triple, coverage, five points, g1 in double precision) and the grid and box searches with their
  outputs; no proof or quoted number of the paper uses them.
- `checks/arc_exact.py`: the exact arc searches of the written proof for five to eight points, and the nine-point
  run near the octagon values that shows that arc data with rule w3a do not suffice for nine points (rational dual
  certificates and rational witnesses; NumPy and SciPy HiGHS). For at most four points the written notes use BCGH.
  `bash runs/arc/run.sh` writes the eleven search outputs in `runs/arc/`.
- `checks/arc_w2_eval.py`: an independent exact evaluator of given arc sets (no search); `bash runs/arc/eval.sh`
  writes the seven `runs/arc/*_eval.txt` files.
- `runs/arc/octagon_n9_true.py`: the true margins of Lemmas W3 and W4 at the nine-point octagon set, numerical
  (double precision). Build `./true_margin` first (it includes the exact makespan solver `src/ftp.c`), then run
  the script with its header line:

  ```sh
  cc -O3 -I. -o true_margin checks/true_margin.c -lm
  { echo "# python3 -I runs/arc/octagon_n9_true.py"; python3 -I runs/arc/octagon_n9_true.py; } > runs/arc/w3a_n9_octagon_true.txt
  ```

  `src/ftp.c` also contains the grid and box search commands of the notes, whose outputs are not copied.
- Numerical evidence quoted in the paper's section on ten points and more, not part of any proof:
  `runs/w4/` (`run.sh`, `heavy.sh` and their outputs, with the norm files `runs/w2_uncovered_n7.txt` and
  `runs/w3d_n6.txt`) searches for the smallest true W4 margin, and `runs/w3_tight_octagon_n17.txt`,
  `runs/w3_tight_octagon_n20.txt` hold the point sets with the smallest W3 margins found, each with its recheck
  command. The W4 margin +0.329 at the n = 17 set is not saved as a file; with `./true_margin` built as above,
  `bash -c './true_margin eval w4 poly:4 $(grep -v "^#" runs/w3_tight_octagon_n17.txt)'` recomputes it
  (+3.290e-01). The smallest κ1 over norms that the paper quotes comes from the random norm search
  `ftp gsearch` of `src/ftp.c`; its output is not saved.
- `checks/chord_exact.py`, `checks/check_bins.py`: the exact nine-point chord search over the 12 bins of Λ and the
  coverage check. `WORKERS=<n> bash runs/n9/run.sh` reruns the search, one output file per bin, and then the
  check; `python3 -I checks/check_bins.py runs/n9/bins.txt runs/n9` checks the saved outputs alone. Six of the
  saved bins are split by task over two machines (14 `dfs_exact_*_partK.txt` files); move them away before a
  rerun, or `check_bins.py` reads both.
- `checks/g1_certify.c`: Proposition G by interval branch and bound; `bash runs/g1/run.sh` writes
  `runs/g1/g1_margin0.txt` and `g1_margin009.txt`. `checks/g1_certify.py` is the same algorithm in Python at
  margin 0, whose docstring states the inequality. The paper also mentions that at margin 0.2 boxes remain
  unresolved; that run is not saved (the slack of the inequality is below 0.2 in places, as the notes say, so it
  cannot succeed).
- `checks/beta_certify.c`: Lemma B by interval branch and bound; `bash runs/n9/run_beta.sh` writes
  `runs/n9/beta_cert_*.txt` and leaves the binary `beta_certify` in this folder.
- `checks/projection_check.py`: the numerical check of the projection argument.

The outputs in `runs/arc/` and `runs/g1/` start with their command; the commands of `runs/n9/` are in `run.sh`
and `run_beta.sh`. Rerunning a script overwrites its outputs.
