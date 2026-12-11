#!/bin/bash
# Run E's unfinished bank P=100 prefixes through regrow_split.sh, one after another with 2 cores each.
# Resumable: re-run after a container restart.
cd "$(dirname "$0")"
for IDX in 0 41; do ./regrow_split.sh bank 100 $IDX 6 1000000000 2 > logs/split_$IDX.out 2>&1 < /dev/null; done
