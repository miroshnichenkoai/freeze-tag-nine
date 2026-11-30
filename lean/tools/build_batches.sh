#!/bin/bash
# Builds the chunk modules of a plan in batches of BATCH (each lake build runs its targets in parallel), then the
# main module. Usage: build_batches.sh <tag> <batch>; log lines go to stdout.
set -u
cd ~/lean-research
export PATH=$HOME/.elan/bin:$PATH
tag=$1; batch=$2
chunks=$(ls FreezeTag/${tag}Chunk*.lean | sed 's#FreezeTag/##; s#\.lean##' | sort -t k -k2 -n)
set -- $chunks
while [ $# -gt 0 ]; do
  targets=""
  for _ in $(seq 1 $batch); do [ $# -gt 0 ] && { targets="$targets FreezeTag.$1"; shift; }; done
  start=$(date +%s)
  if ! lake build $targets > /tmp/ft_build_$tag.log 2>&1; then echo "FAILED:$targets"; grep -m5 error /tmp/ft_build_$tag.log; exit 1; fi
  echo "$(date +%H:%M:%S) built$targets in $(( $(date +%s) - start )) s"
done
start=$(date +%s)
if lake build FreezeTag.$tag > /tmp/ft_build_$tag.log 2>&1; then echo "$(date +%H:%M:%S) main $tag ok in $(( $(date +%s) - start )) s"; else echo "main $tag FAILED"; grep -m5 error /tmp/ft_build_$tag.log; exit 1; fi
