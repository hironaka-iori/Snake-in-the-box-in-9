#!/bin/bash
# after the KMAX=9 window cache is complete: single-segment sweep (2 jobs) + all L=15 words (2 shards), then L=16 (4 shards)
cd "$(dirname "$0")"
until [ $(grep -c WDONE logs/windows_r9.txt) -ge 4 ]; do sleep 60; done
./run_single.sh 193 2 &
KMAX=9 NODELIM=120 ./run_enum.sh 15 193 2
wait
while pgrep -f "chainw 5 4 193 -e 15" >/dev/null; do sleep 60; done
KMAX=9 NODELIM=120 ./run_enum.sh 16 193 4
