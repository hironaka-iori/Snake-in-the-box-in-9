#!/bin/bash
# Exact suffix regrowth of ONE prefix, split into restartable pieces.
# Usage: regrow_split.sh SET P IDX [K] [CAP] [JOBS]
#   SET P IDX: prefix number IDX (0-based line) of prefixes/SET_P.txt, as in regrow_shard.sh.
#   K (default 6): the prefix is split into all its extensions by K more edges (split_prefix.py).
#   CAP (default 1000000000): DFS node cap per piece. A piece that hits the cap is split again by K edges.
#   JOBS (default 1): pieces run in parallel.
# Each piece runs the exact endgame DFS of beam.c with B0=191, i.e. it only asks whether a completion of
# >= 192 edges exists (reported max 191 = none). The pieces partition the DFS tree of the prefix, so
# "no piece reaches 192" is the same verdict as the unsplit regrow_shard.sh run.
# State lives in logs/split/SET_P_IDX/: queue.txt ("id<TAB>vertex list"), done.txt ("id max nodes status").
# Re-running resumes: finished pieces are skipped, a piece killed mid-run restarts from its start.
# When every piece is exact, "idx=IDX max=M nodes=N secs=S split" is appended to logs/shard/SET_P_split.log.
# Any completion of >= 192 edges is checked with src/check.py and appended to logs/shard/FOUND192.txt.
set -u
SET=$1; P=$2; IDX=$3; K=${4:-6}; CAP=${5:-1000000000}; JOBS=${6:-1}
CAP=$(awk -v c="$CAP" 'BEGIN{printf "%.0f", c}')  # accept 1e9-style values; the -gt test below needs an integer
D="$(cd "$(dirname "$0")" && pwd)"; cd "$D"
BIN="$D/beam_split"
if [ ! -x "$BIN" ] || [ beam.c -nt "$BIN" ]; then gcc -O3 -march=native -fopenmp -o "$BIN.tmp.$$" beam.c -lm && mv "$BIN.tmp.$$" "$BIN"; fi
[ -f prefixes/${SET}_${P}.txt ] || python3 make_prefixes.py $SET $P >/dev/null
W="$D/logs/split/${SET}_${P}_${IDX}"; mkdir -p "$W" logs/shard
Q="$W/queue.txt"; DONE="$W/done.txt"; touch "$DONE"
CHECK="$D/../../40-lower-bound-search/src/check.py"
if [ ! -s "$Q" ]; then
  sed -n "$((IDX+1))p" prefixes/${SET}_${P}.txt | python3 split_prefix.py 9 "$K" | awk '{print "r." NR-1 "\t" $0}' > "$Q.tmp" && mv "$Q.tmp" "$Q"
fi
export BIN W Q DONE CHECK CAP K SET P IDX D
piece() {
  id=$1; tmp="$W/run_$id"
  awk -F'\t' -v id="$id" '$1==id{print $2; exit}' "$Q" > "$tmp.in"
  len=$(( $(wc -w < "$tmp.in") - 1 ))
  rm -f "$tmp.out"
  OMP_NUM_THREADS=1 "$BIN" n=9 W=10 E=$len P=$len ET=-1 NL=$CAP B0=191 init="$tmp.in" report=192 out="$tmp.out" > "$tmp.err" 2>&1
  line=$(grep -m1 '^state 0 ' "$tmp.err")
  if [ -z "$line" ]; then echo "piece $id ERROR $(tail -1 "$tmp.err")" >&2; return; fi
  mx=$(echo "$line" | awk '{print $4}'); nd=$(echo "$line" | awk '{print $6}')
  if grep -qE '^BEST (19[2-9]|2[0-9][0-9]) ' "$tmp.out" 2>/dev/null; then
    grep -E '^BEST (19[2-9]|2[0-9][0-9]) ' "$tmp.out" | while read -r l; do
      echo "$l" > "$tmp.cand"
      if python3 "$CHECK" 9 "$tmp.cand" | grep -qE "edges=(19[2-9]|2[0-9][0-9]) OK"; then
        echo "FOUND192 ${l#*: }"; echo "$SET P=$P idx=$IDX piece=$id ${l}" >> "$D/logs/shard/FOUND192.txt"; fi
    done
  fi
  if [ "$nd" -gt "$CAP" ]; then
    # over the cap: split this piece by K more edges and queue the sub-pieces before marking it split
    python3 "$D/split_prefix.py" 9 "$K" < "$tmp.in" 2>/dev/null | awk -v id="$id" '{print id "." NR-1 "\t" $0}' > "$tmp.sub"
    flock "$Q" -c "cat '$tmp.sub' >> '$Q'"
    flock "$DONE" -c "echo '$id - $nd split' >> '$DONE'"
  else
    flock "$DONE" -c "echo '$id $mx $nd exact' >> '$DONE'"
  fi
  rm -f "$tmp.in" "$tmp.out" "$tmp.err" "$tmp.cand" "$tmp.sub"
}
export -f piece
t0=$(date +%s)
while :; do
  todo=$(awk -F'\t' -v F="$DONE" 'BEGIN{while((getline l < F) > 0){split(l, a, " "); d[a[1]]=1}} !($1 in d){print $1}' "$Q")
  todo=$(echo "$todo" | sort -u | sed '/^$/d')
  [ -z "$todo" ] && break
  echo "$todo" | xargs -P "$JOBS" -I{} bash -c 'piece {}'
done
if [ -s "$DONE" ] && ! grep -q "^idx=$IDX " "logs/shard/${SET}_${P}_split.log" 2>/dev/null; then
  read mx nd < <(awk '$4=="exact"{if($2>m)m=$2} {s+=$3} END{print m, s}' "$DONE")
  echo "idx=$IDX max=$mx nodes=$nd secs=$(( $(date +%s) - t0 )) split K=$K CAP=$CAP pieces=$(grep -c exact "$DONE")" >> "logs/shard/${SET}_${P}_split.log"
fi
tail -1 "logs/shard/${SET}_${P}_split.log"
