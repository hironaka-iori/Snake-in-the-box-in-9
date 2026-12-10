#!/bin/bash
# Cube-and-conquer shard for the full one-crossing Q9 question.
# usage: onecross_shard.sh W NW      (run from anywhere; resumable)
# env:   KA KB (cube depth, default 5 5), TL (seconds per cube, default 3600),
#        P (parallel cubes, default 4), RETRY=1 to rerun cubes that ended in TIMEOUT.
# Output: logs/onecross_cubes/N9_K${KA}_${KB}/res_W.txt, one line per cube
#         (UNSAT / SAT / TIMEOUT); any checked >=192 snake is tagged FOUND192 and
#         copied to logs/onecross_cubes/FOUND192.txt.
set -u
W=$1; NW=$2
KA=${KA:-5}; KB=${KB:-5}; TL=${TL:-3600}; P=${P:-4}; RETRY=${RETRY:-0}
D=$(cd "$(dirname "$0")" && pwd)
OUT=$D/logs/onecross_cubes/N${OC_N:-9}_K${KA}_${KB}; mkdir -p "$OUT"
RES=$OUT/res_$W.txt; touch "$RES"
python3 -c "import pysat" 2>/dev/null || pip install -q python-sat
command -v cadical >/dev/null || { echo "cadical not found in PATH"; exit 1; }
N=$(python3 "$D/onecross_cubes.py" list $KA $KB)
echo "$(date) shard $W/$NW of $N cubes (K=$KA,$KB TL=$TL P=$P)"
if [ "$RETRY" = 1 ]; then
  DONE=$(awk '$0 !~ / TIMEOUT / {split($1,a,":"); print a[3]}' "$RES" | sort -u)
else
  DONE=$(awk '{split($1,a,":"); print a[3]}' "$RES" | sort -u)
fi
seq $W $NW $((N-1)) | grep -vxF -f <(echo "$DONE"; echo "x") | \
  xargs -P $P -I{} bash -c "line=\$(python3 '$D/onecross_cubes.py' solve $KA $KB {} $TL 2>&1 | tail -n 1); \
    ( flock 9; echo \"\$line\" >> '$RES'; \
      case \"\$line\" in *FOUND192*) echo \"\$line\" >> '$D/logs/onecross_cubes/FOUND192.txt'; echo \"FOUND192 \$line\";; esac ) 9>'$RES.lock'"
echo "$(date) shard $W done: $(grep -c ' UNSAT ' "$RES") UNSAT, $(grep -c ' TIMEOUT ' "$RES") TIMEOUT, $(grep -c ' SAT ' "$RES") SAT"
