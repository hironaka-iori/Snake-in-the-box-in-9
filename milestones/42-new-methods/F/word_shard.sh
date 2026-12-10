#!/bin/bash
# Exact per-light-word SAT (wordsat.py) over words.txt, shard W of NW, 4 words in parallel. Resumable:
# words already logged in logs/shard_W_NW.txt are skipped. One line per word: SAT/UNSAT/TIMEOUT ...
# A SAT at V=193 (192 edges) is checked with src/check.py, appended to logs/FOUND192.txt and printed as FOUND192.
# Usage: word_shard.sh W NW [V=193] [TIMEOUT_S=3600] [JOBS=4]
# Needs: python3, pip package python-sat (installed here if missing).
cd "$(dirname "$0")"; mkdir -p logs
W=$1; NW=$2; V=${3:-193}; TO=${4:-3600}; J=${5:-4}
python3 -c "import pysat" 2>/dev/null || pip install -q python-sat
LOG=logs/shard_${W}_${NW}_V${V}.txt; touch $LOG
awk -v w=$W -v nw=$NW 'NR%nw==w {print $1}' words.txt | while read wd; do
  grep -q "word=$wd " $LOG || echo $wd; done |
  xargs -P $J -I{} sh -c '
    r=$(timeout $(( '$TO' + 300 )) python3 wordsat.py {} '$V' '$TO'); [ -z "$r" ] && r="KILLED word={} V='$V'"
    echo "$r" >> '$LOG'
    case "$r" in SAT*) if [ '$V' -ge 193 ]; then echo "$r" | cut -d: -f2 > logs/cand_{}.txt
        c=$(python3 ../../40-lower-bound-search/src/check.py 9 logs/cand_{}.txt)
        echo "FOUND192 $c $r" | tee -a logs/FOUND192.txt; fi;; esac'
echo "shard $W/$NW done: $(wc -l < $LOG) lines"
