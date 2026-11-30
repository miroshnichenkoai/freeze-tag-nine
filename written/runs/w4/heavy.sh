#!/bin/bash
# Longer W4 searches: the octagon at n = 10..16 with two seeds, and joint searches over norms of
# k = 4, 6, 8 vectors at n = 10, 12, 14. One output file per job in runs/w4/heavy/.
# Usage (from the repository root, after runs/w4/run.sh has built ./true_margin): runs/w4/heavy.sh <parallel jobs>
set -e
mkdir -p runs/w4/heavy
{
  for n in 10 11 12 13 14 15 16; do for seed in 51 52; do echo "search poly:4 $n 300 150000 $seed"; done; done
  for k in 4 6 8; do for n in 10 12 14; do echo "nsearch $k $n 100 100000 61"; done; done
} | xargs -P "$1" -L 1 bash -c 'f=$(echo "$0_$1_$2_$5" | tr ":/" "__"); ./true_margin $0 w4 $1 $2 $3 $4 $5 > runs/w4/heavy/$f.txt'
