#!/bin/bash
# usage: run_nm.sh TAG LEVEL [extra args]; NMCS on Q9, loops forever with fresh seeds (resumable, logs append)
cd "$(dirname "$0")"
TAG=$1; L=$2; shift 2
while true; do
  S=$(( $(date +%s%N) % 1000000007 ))
  ./bin/nrpa4 -n 9 -m 1 -l $L -s $S -r 189 -o logs/q9_$TAG.log -t 3000 "$@"
done
