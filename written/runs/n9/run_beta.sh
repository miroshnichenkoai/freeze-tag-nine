#!/bin/bash
# Lemma B (proofs/disk_strategy.md, "Nine points"): certified bounds beta < b on the 12 Lambda bins of
# beta_bins.txt (lines "<LAM_LO> <LAM_HI> <b>"), minimum box width 0.0005 below Lambda = 3 and 0.001 above.
set -euo pipefail
cd "$(dirname "$0")/../.."
cc -O2 -o beta_certify checks/beta_certify.c -lm
while read -r lo hi b; do
  w=$(awk -v lo="$lo" 'BEGIN { print (lo < 3.0) ? "0.0005" : "0.001" }')
  ./beta_certify "$w" "$lo" "$hi" "$b" > "runs/n9/beta_cert_${lo}_${hi}.txt"
done < runs/n9/beta_bins.txt
tail -q -n 1 runs/n9/beta_cert_*.txt
