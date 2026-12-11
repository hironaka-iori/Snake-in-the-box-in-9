#!/bin/bash
# Run E's bank P=100 prefix idx 0 through regrow_split.sh with 2 cores (idx 41 reassigned to M1).
# Resumable: re-run after a container restart.
cd "$(dirname "$0")"
for IDX in 0; do ./regrow_split.sh bank 100 $IDX 6 1000000000 2 > logs/split_$IDX.out 2>&1 < /dev/null; done
