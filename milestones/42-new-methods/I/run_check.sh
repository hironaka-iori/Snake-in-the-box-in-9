#!/bin/bash
# Cross-check of class (2,0) at 192 without the prefix symmetry breaking of cnc.py (only SymModel's own
# "path leaves 0 along coordinate 0 or 1"). Restart-safe.
cd "$(dirname "$0")"
nice -n 10 python3 cnc.py --k 2 --edges 192 --depth 5 --nocanon --tl 300 --workers 2 --log logs/check_k2_e192_d5_nocanon.jsonl
echo CHECKDONE
