#!/bin/bash
# usage: run.sh TAG LEVEL MODE K [extra args]; loops forever with fresh seeds, logs append (resumable).
cd "$(dirname "$0")"
TAG=$1; L=$2; C=$3; K=$4; shift 4
while true; do
  S=$(( $(date +%s%N) % 1000000007 ))
  ./bin/nrpa -n 9 -l $L -c $C -k $K -s $S -r 189 -o logs/q9_$TAG.log -t 3000 "$@"
done
