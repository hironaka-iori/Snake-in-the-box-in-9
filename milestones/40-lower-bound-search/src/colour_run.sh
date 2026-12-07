#!/bin/bash
# colourlns batch (six-coordinate projections, four-colour lifting): 4 parallel streams of 15-minute runs from the 131 bank 191s plus 95 fleet snakes of 189-191 edges, varied T and P.
# usage (from milestones/40-lower-bound-search): setsid nohup src/colour_run.sh [IDX] > logs/colour/run.out 2>&1 < /dev/null &
# IDX (default 0) offsets the seeds so that different machines run different streams; STREAMS (default "1 2 3 4") picks the stream numbers to run. Seeds already in summary.txt are skipped, so a relaunch resumes instead of repeating.
cd "$(dirname "$0")/.."
mkdir -p bin logs/colour
gcc -O2 -o bin/colourlns src/colourlns.c -lm
[ -s logs/colour/seeds.txt ] || { python3 -c "
import json
for e in json.load(open('../../work/bank9.json')): print(' '.join(map(str, e['vertex_sequence'])))"; cat data/fleet_seeds_189plus.txt; } > logs/colour/seeds.txt
IDX=${1:-0}
run(){ k=$1; for r in $(seq 1 400); do
  T=$(python3 -c "import random;print(random.choice([1.0,2.0,3.0]))"); P=$(python3 -c "import random;print(random.choice([1,2]))"); K=$(python3 -c "import random;print(random.choice([6,10]))")
  s=$((IDX*100000+k*10000+r)); grep -q "^$s " logs/colour/summary.txt 2>/dev/null && continue; K=$K P=$P bin/colourlns -s $s -t 900 -T $T -r 192 -w 24 -b 3000 -i logs/colour/seeds.txt -o logs/colour/found.out 2> logs/colour/run_$s.err
  echo "$s T=$T P=$P K=$K $(head -1 logs/colour/run_$s.err | cut -d' ' -f3-9) | $(tail -1 logs/colour/run_$s.err)" >> logs/colour/summary.txt
done; }
for k in ${STREAMS:-1 2 3 4}; do run $k & done; wait
