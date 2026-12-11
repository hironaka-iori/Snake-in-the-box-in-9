#!/bin/bash
# graduated soundness test: fix first k segments of bank snake IDX, search must re-find >= V vertices
cd "$(dirname "$0")"; IDX=${1:-0}; V=${2:-192}; OUT=logs/bankgrad_$IDX.txt
for k in ${KS:-19 17 15 13 11 9 7 5 3 1 0}; do read W FX < <(python3 bankseed.py $IDX $k)
  grep -q "^k=$k " $OUT 2>/dev/null && continue
  r=$(FIX=$FX KMAX=${KMAX:-7} timeout ${TO:-3600} ./chainw 5 4 $V $W 2>/dev/null | grep -E "^(SAT|UNSAT)")
  echo "k=$k ${r:-TIMEOUT}" >> $OUT
done
