#!/bin/bash
# Word 0121012 is run by the coordinator (results in logs/snap/oneseg_V193_coord.txt).
# Units in assigned_elsewhere.txt run on other machines (word 0102010 S=0 shards 70-99: worker M5; 60-69: worker M4).
# Exhaustive one-segment-per-fibre (Hamiltonian light word) decision in Q6 x Q3 at V vertices.
# Units: word x S (position of the first maximal segment) x shard (of NSH). Resumable.
# usage: setsid nohup ./run_oneseg.sh V NSH P > /dev/null 2>&1 &
cd "$(dirname "$0")"
V=${1:-193}; NSH=${2:-100}; P=${3:-4}
LOG=logs/oneseg_V${V}.txt; touch $LOG
for w in 0102010 0102101; do for S in 3 2 1 0; do for k in $(seq 0 $((NSH-1))); do
  echo "$w $S $k"; done; done; done | while read w S k; do
  grep -q "word=$w V=$V S=$S shard=$k/$NSH " $LOG || grep -qx "$w $S $k" logs/skip_units.txt assigned_elsewhere.txt 2>/dev/null || echo "$w $S $k"; done | \
  xargs -P $P -L 1 bash -c 'r=$(LF=0 ./fchain 6 3 $0 '"$V"' $1 $2 '"$NSH"' 1000); echo "$r" | grep -E "^(SOL|DONE)" >> '"$LOG"
