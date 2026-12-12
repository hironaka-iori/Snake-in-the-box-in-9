#!/bin/bash
# all canonical light words of length L, decide each at V vertices (CPU-time limit NODELIM s per word; TIMEOUT words
# are re-run later by run_timeouts.sh). P shards in parallel. Resumable: an unfinished shard log is re-read and its
# decided words are skipped (RESUME), new lines are appended.
cd "$(dirname "$0")"; L=$1; V=${2:-193}; P=${3:-1}; K=${KMAX:-5}; NL=${NODELIM:-30}
for s in $(seq 0 $((P-1))); do
  OUT=logs/enum_L${L}_V${V}_s${s}of${P}.txt
  grep -q ENUMDONE $OUT 2>/dev/null && continue
  pgrep -f "chainw 5 4 $V -e $L $P $s\$" >/dev/null && continue
  RESUME=$OUT NODELIM=$NL SKIPHAM=1 KMAX=$K setsid nohup ./chainw 5 4 $V -e $L $P $s >> $OUT 2>>logs/enum_L${L}_resume.err &
done
