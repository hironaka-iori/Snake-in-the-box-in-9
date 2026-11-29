#!/bin/bash
# Radius-3 projection edit neighbourhood of the 131 bank 191s, one farm machine's share.
# usage (from the repo root): setsid nohup milestones/40-lower-bound-search/src/nbr3.sh IDX \
#          > nbr3_IDX.out 2>&1 < /dev/null &
# IDX in 0..35 runs slices 4*IDX .. 4*IDX+3 of 144 in parallel, alongside the fleet.
# Results: milestones/40-lower-bound-search/logs/projnbr/slice_K.out (SUMMARY + any FOUND lines).
set -e
cd "$(dirname "$0")/.."
IDX=$1; N=144
mkdir -p bin logs/projnbr
gcc -O2 -o bin/projnbr src/projnbr.c -lm
python3 -c "
import json
for e in json.load(open('../../work/bank9.json')): print(' '.join(map(str, e['vertex_sequence'])))
" > logs/projnbr/bank191.txt
for j in 0 1 2 3; do
  K=$((4*IDX+j))
  bin/projnbr 3 1 192 $K $N < logs/projnbr/bank191.txt > logs/projnbr/slice_$K.out 2> logs/projnbr/slice_$K.err &
done
wait
cat logs/projnbr/slice_$((4*IDX)).out logs/projnbr/slice_$((4*IDX+1)).out \
    logs/projnbr/slice_$((4*IDX+2)).out logs/projnbr/slice_$((4*IDX+3)).out
echo "nbr3 machine $IDX done $(date -u)"
