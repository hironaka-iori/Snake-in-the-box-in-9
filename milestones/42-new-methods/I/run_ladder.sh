#!/bin/bash
# Exact maxima ladder for classes (2,0) and (2,1) in Q9 (restart-safe).
cd "$(dirname "$0")"
for spec in "2 170" "2 171" "2 160" "2 161"; do
  set -- $spec
  nice -n 5 python3 cnc.py --k $1 --edges $2 --depth 8 --tl 300 --workers 4 --log logs/ladder_k$1_e$2_d8.jsonl
done
echo LADDERDONE
