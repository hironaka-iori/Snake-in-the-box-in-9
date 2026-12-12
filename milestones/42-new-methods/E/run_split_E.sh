#!/bin/bash
# Run E's assigned bank P=100 prefixes through regrow_split.sh with 3 cores, one after another.
# idx 0 done (max=191); idx 41 reassigned to M1; idx 7 then 6 taken from M5's queue.
# Resumable: re-run after a container restart (finished idx are skipped).
cd "$(dirname "$0")"
for IDX in 7 6; do
  grep -qs "^idx=$IDX " logs/shard/bank_100_split.log && continue
  ./regrow_split.sh bank 100 $IDX 6 1000000000 3 > logs/split_$IDX.out 2>&1 < /dev/null
done
