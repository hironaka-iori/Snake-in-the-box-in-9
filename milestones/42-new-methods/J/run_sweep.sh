#!/bin/bash
# restart-safe: re-run to resume; skips logged instances
cd "$(dirname "$0")"
L=${1:-40}; T=${2:-60}
nohup python3 sweep2.py $L $T $(nproc) >> logs/sweep2_L${L}.out 2>&1 &
echo $!
