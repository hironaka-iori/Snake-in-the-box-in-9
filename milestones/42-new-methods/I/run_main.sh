#!/bin/bash
# Restart-safe main sweep: every class (k, w) at N = 192 (w = 0) / 193 (w = 1), cube depth D.
# Relaunch with the same command; cubes already in the logs are skipped.
cd "$(dirname "$0")"
D=${D:-8}; TL=${TL:-300}
for spec in "1 192 6" "1 193 6" "2 192 $D" "2 193 $D" "3 192 $D" "3 193 $D" "4 192 $D" "4 193 $D"; do
  set -- $spec
  nice -n 5 python3 cnc.py --k $1 --edges $2 --depth $3 --tl $TL --workers 4 --log logs/main_k$1_e$2_d$3.jsonl
done
echo ALLDONE
