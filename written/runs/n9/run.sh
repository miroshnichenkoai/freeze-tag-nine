#!/bin/bash
# Proposition 9 (proofs/disk_strategy.md, "Nine points"): the exact chord search over the 12 Lambda bins of
# bins.txt (lines "<LAM_LO> <LAM_HI> <b>", with b from Lemma B), then the coverage check. Needs numpy and scipy.
# WORKERS processes per bin. The saved outputs were made by the same commands, with some bins split by task
# ids over two machines (TASKS=<ids> gives a part file dfs_exact_<lo>_<hi>_partK.txt); check_bins.py accepts
# any split as long as every task id 0..55 is reported with no open leaf.
# In the saved tracebacks of the second machine the Windows user name is replaced by "user".
set -euo pipefail
cd "$(dirname "$0")/../.."
WORKERS=${WORKERS:?set WORKERS, the number of processes per bin}
while read -r lo hi b; do
  out="runs/n9/dfs_exact_$(echo "$lo" | tr / _)_$(echo "$hi" | tr / _).txt"
  OPENBLAS_NUM_THREADS=1 python3 -I checks/chord_exact.py 9 9/100 "$b" "$lo" "$hi" exact 20 "$WORKERS" > "$out" 2>&1
done < runs/n9/bins.txt
python3 -I checks/check_bins.py runs/n9/bins.txt runs/n9
