#!/bin/bash
# Gate 4: leanchecker on every module of the import closure of FreezeTag.Main (4 at a time, memory-capped).
cd ~/lean-research
export PATH=$HOME/.elan/bin:$PATH
sed "s#/#.#g; s#\.lean\$##" /tmp/ft_closure.txt > /tmp/ft_modules.txt
check() {
  out=$(systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 lake env leanchecker "$1" 2>&1); code=$?
  if [ $code -eq 0 ]; then echo "ok $1"; else echo "FAIL $1 code $code: $(echo "$out" | tail -2 | tr "\n" " ")"; fi
}
export -f check
start=$(date +%s)
xargs -P 4 -I{} bash -c "check {}" < /tmp/ft_modules.txt > ~/lean-research/FreezeTag/checker.log 2>&1
echo "done in $(( $(date +%s) - start )) s: $(grep -c "^ok" ~/lean-research/FreezeTag/checker.log) ok, $(grep -c "^FAIL" ~/lean-research/FreezeTag/checker.log) failed" >> ~/lean-research/FreezeTag/checker.log
