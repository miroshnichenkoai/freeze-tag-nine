#!/bin/bash
# Builds the cover theorems (3 files at a time), the top cover, C9Main and Main, each lake build under a cap.
cd ~/lean-research
export PATH=$HOME/.elan/bin:$PATH
b() {
  start=$(date +%s)
  if ! systemd-run --user --scope -q -p MemoryMax=$1 -p MemorySwapMax=0 lake build $2 > /tmp/ft_cov.log 2>&1; then
    echo "FAILED $2"; grep -m5 -A3 error /tmp/ft_cov.log; exit 1
  fi
  echo "$(date +%H:%M:%S) $2 in $(( $(date +%s) - start )) s"
}
b 8G FreezeTag.C9CovDefs
n=$(ls FreezeTag/C9Cov[0-9]*.lean | wc -l)
for k in $(seq 45 1 $((n - 1))); do
  t=""; for d in 0; do [ $((k + d)) -lt $n ] && t="$t FreezeTag.C9Cov$((k + d))"; done
  b 14G "$t"
done
b 12G FreezeTag.C9CovTop
b 12G FreezeTag.C9Main
b 14G FreezeTag.Main
echo all done
