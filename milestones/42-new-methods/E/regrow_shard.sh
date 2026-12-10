#!/bin/bash
# Exact suffix regrowth, sharded and resumable.
# Usage: regrow_shard.sh SET P W NW [JOBS]
#   SET = bank | nb190 | nb189 ; P = prefix length (edges) ; shard W of NW (0 <= W < NW) ; JOBS parallel (default 4)
# Each prefix in prefixes/SET_P.txt with index i % NW == W is completed by an exact DFS (beam.c endgame, no node
# limit). One line per finished prefix is appended to logs/shard/SET_P_W_of_NW.log:
#   idx=<i> max=<exact max completion> nodes=<DFS nodes> secs=<wall s>
# Re-running skips indices already logged. Any completion of >= 192 edges is checked with src/check.py
# and printed as "FOUND192 <vertex list>" (also appended to logs/shard/FOUND192.txt).
set -u
SET=$1; P=$2; W=$3; NW=$4; JOBS=${5:-4}
D="$(cd "$(dirname "$0")" && pwd)"; cd "$D"
BIN="$D/beam_shard"
if [ ! -x "$BIN" ] || [ beam.c -nt "$BIN" ]; then gcc -O3 -march=native -fopenmp -o "$BIN.tmp.$$" beam.c -lm && mv "$BIN.tmp.$$" "$BIN"; fi
[ -f prefixes/${SET}_${P}.txt ] || python3 make_prefixes.py $SET $P >/dev/null
mkdir -p logs/shard/tmp
LOG="logs/shard/${SET}_${P}_${W}_of_${NW}.log"; touch "$LOG"
CHECK="$D/../../40-lower-bound-search/src/check.py"
export BIN SET P LOG CHECK D
one() {
  i=$1; tag="${SET}_${P}_$i"; tmp="$D/logs/shard/tmp/$tag"
  sed -n "$((i+1))p" "$D/prefixes/${SET}_${P}.txt" > "$tmp.in"
  rm -f "$tmp.out"; t0=$(date +%s)
  OMP_NUM_THREADS=1 "$BIN" n=9 W=10 E=$P P=$P ET=-1 NL=1000000000000000 init="$tmp.in" report=192 out="$tmp.out" > "$tmp.err" 2>&1
  line=$(grep -m1 '^state 0 ' "$tmp.err")
  if [ -z "$line" ]; then echo "idx=$i ERROR $(tail -1 "$tmp.err")" >&2; return; fi
  mx=$(echo "$line" | awk '{print $4}'); nd=$(echo "$line" | awk '{print $6}')
  if grep -qE '^BEST (19[2-9]|2[0-9][0-9]) ' "$tmp.out" 2>/dev/null; then
    grep -E '^BEST (19[2-9]|2[0-9][0-9]) ' "$tmp.out" | while read -r l; do
      echo "$l" > "$tmp.cand"
      if python3 "$CHECK" 9 "$tmp.cand" | grep -qE "edges=(19[2-9]|2[0-9][0-9]) OK"; then
        echo "FOUND192 ${l#*: }"; echo "$SET P=$P idx=$i ${l}" >> "$D/logs/shard/FOUND192.txt"; fi
    done
  fi
  echo "idx=$i max=$mx nodes=$nd secs=$(( $(date +%s) - t0 ))" >> "$LOG"
  rm -f "$tmp.in" "$tmp.out" "$tmp.err" "$tmp.cand"
}
export -f one
N=$(wc -l < prefixes/${SET}_${P}.txt)
todo=""
for ((i=W; i<N; i+=NW)); do grep -q "^idx=$i " "$LOG" || todo="$todo $i"; done
echo "shard $W/$NW of $SET P=$P: $N prefixes total, $(echo $todo | wc -w) to do"
[ -n "$todo" ] && printf '%s\n' $todo | xargs -P "$JOBS" -I{} bash -c 'one {}'
echo "shard done: $(wc -l < "$LOG") prefixes logged; max values:"; awk '{print $2}' "$LOG" | sort | uniq -c
