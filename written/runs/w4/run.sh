#!/bin/bash
# Search for the minimum of the true W4 margin (checks/true_margin.c): seven fixed norms and a joint
# search over polygonal norms given by k vectors. One output file per job in runs/w4/out/.
# Usage (from the repository root): runs/w4/run.sh <parallel jobs>
set -e
cc -O3 -I. -o true_margin checks/true_margin.c -lm
mkdir -p runs/w4/out
{
  for nm in poly:4 poly:5 poly:6 poly:8 poly:32 file:runs/w2_uncovered_n7.txt file:runs/w3d_n6.txt; do
    for n in 5 6 7 8 9 10 12 14 16 18 20; do echo "search $nm $n 40 60000 31"; done
  done
  for k in 4 6 8 10; do
    for n in 6 8 10 12 14 16; do echo "nsearch $k $n 20 60000 41"; done
  done
} | xargs -P "$1" -L 1 bash -c 'f=$(echo "$0_$1_$2" | tr ":/" "__"); ./true_margin $0 w4 $1 $2 $3 $4 $5 > runs/w4/out/$f.txt'
