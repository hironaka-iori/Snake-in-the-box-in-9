#!/bin/bash
# foldlns batch: 4 parallel streams of 15-minute runs from the 131 bank 191s, varied T and P.
# usage (from milestones/40-lower-bound-search): setsid nohup src/fold_run.sh [IDX] > logs/fold/run.out 2>&1 < /dev/null &
# IDX (default 0) offsets the seeds so that different machines run different streams; STREAMS (default "1 2 3 4") picks the stream numbers to run. Seeds already in summary.txt are skipped, so a relaunch resumes instead of repeating.
cd "$(dirname "$0")/.."
mkdir -p bin logs/fold
gcc -O2 -o bin/foldlns src/foldlns.c -lm
[ -s logs/fold/bank191.txt ] || python3 -c "
import json
for e in json.load(open('../../work/bank9.json')): print(' '.join(map(str, e['vertex_sequence'])))" > logs/fold/bank191.txt
IDX=${1:-0}
run(){ k=$1; for r in $(seq 1 400); do
  T=$(python3 -c "import random;print(random.choice([1.0,1.5,2.0]))"); P=$(python3 -c "import random;print(random.choice([1,2]))")
  s=$((IDX*100000+k*10000+r)); grep -q "^$s " logs/fold/summary.txt 2>/dev/null && continue; P=$P bin/foldlns -s $s -t 900 -T $T -r 192 -w 24 -b 3000 -i logs/fold/bank191.txt -o logs/fold/found.out 2> logs/fold/run_$s.err
  echo "$s T=$T P=$P $(head -1 logs/fold/run_$s.err | cut -d' ' -f3-9) | $(tail -1 logs/fold/run_$s.err)" >> logs/fold/summary.txt
done; }
for k in ${STREAMS:-1 2 3 4}; do run $k & done; wait
