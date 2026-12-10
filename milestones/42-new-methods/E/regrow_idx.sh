#!/bin/bash
# Run selected prefix indices of a regrow_shard.sh shard, writing to that shard's log.
# Usage: regrow_idx.sh SET P W NW JOBS i1 i2 ...   (indices already logged are skipped)
# Uses the same one() as regrow_shard.sh (extracted from it at run time, so the two cannot diverge).
set -u
SET=$1; P=$2; W=$3; NW=$4; JOBS=$5; shift 5
D="$(cd "$(dirname "$0")" && pwd)"; cd "$D"
BIN="$D/beam_shard"; LOG="logs/shard/${SET}_${P}_${W}_of_${NW}.log"; touch "$LOG"
CHECK="$D/../../40-lower-bound-search/src/check.py"
export BIN SET P LOG CHECK D
eval "$(sed -n '/^one() {/,/^}/p' "$D/regrow_shard.sh")"
export -f one
todo=""; for i in "$@"; do grep -q "^idx=$i " "$LOG" || todo="$todo $i"; done
echo "regrow_idx $SET P=$P shard $W/$NW: to do:$todo"
[ -n "$todo" ] && printf '%s\n' $todo | xargs -P "$JOBS" -I{} bash -c 'one {}'
echo "regrow_idx done"
