#!/bin/bash
# Exact arc checks of proofs/disk_strategy.md ("Six to eight points" and "Nine points and more"). Each output file starts with its command.
# Run from the repository root: bash runs/arc/run.sh
set -u
one() {
  local out=$1; shift
  { echo "# python3 -I checks/arc_exact.py $*"; /usr/bin/time -p python3 -I checks/arc_exact.py "$@" 2>&1 | grep -v '^progress'; echo "exit ${PIPESTATUS[0]}"; } > "runs/arc/$out.txt"
}
# One job at a time (the n = 8 run takes about 2 min of CPU).
one w2a_n5 w2a 5 0 4 4 rotation
one w2a_n6 w2a 6 0 4 4 rotation
one w2a_n6_g009 w2a 6 9/100 4 4 rotation
one w2a_n6_norotation w2a 6 0 4 4 none
one w2a_n6_gneg w2a 6 -1 4 4 rotation
one w3a_n6_gneg w3a 6 -1 4 4 rotation
one w2a_n7 w2a 7 9/100 4 4 rotation
one w2a_n7_octagon w2a 7 34314/100000 4853/10000 4 rotation
one w3a_n7 w3a 7 0 4 4 rotation
one w3a_n8 w3a 8 0 4 4 rotation
one w3a_n9_octagon w3a 9 0 4853/10000 28285/10000 rotation
