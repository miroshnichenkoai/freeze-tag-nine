#!/bin/bash
# Proposition G by interval branch and bound (checks/g1_certify.c): g1 = 2 Lambda - L - 2 > margin for every norm.
# Run from the repository root: bash runs/g1/run.sh
set -u
cc -O2 -o /tmp/g1_certify checks/g1_certify.c -lm
one() {
  local out=$1; shift
  { echo "# g1_certify $*"; /usr/bin/time -p /tmp/g1_certify "$@" 2>&1; echo "exit ${PIPESTATUS[0]}"; } > "runs/g1/$out.txt"
}
one g1_margin0 0.001 0
one g1_margin009 0.0003 0.09
