#!/bin/bash
# all canonical light words of length L, decide each at V vertices (CPU-time limit NODELIM s per word; TIMEOUT words
# are re-run later without limit). P shards in parallel. Rerun to resume unfinished shards (restarts that shard).
cd "$(dirname "$0")"; L=$1; V=${2:-193}; P=${3:-1}; K=${KMAX:-5}; NL=${NODELIM:-30}
for s in $(seq 0 $((P-1))); do
  OUT=logs/enum_L${L}_V${V}_s${s}of${P}.txt
  grep -q ENUMDONE $OUT 2>/dev/null && continue
  NODELIM=$NL SKIPHAM=1 KMAX=$K setsid nohup ./chainw 5 4 $V -e $L $P $s > $OUT 2>&1 &
done
