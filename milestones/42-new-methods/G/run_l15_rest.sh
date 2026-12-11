#!/bin/bash
# L=15 priority: remaining Hamiltonian words with a 1800 s CPU limit (2 parallel), then L=15 TIMEOUT words at 600 s,
# then resume the stopped L=16 shards. Hard words already running (HARD) are skipped here.
cd "$(dirname "$0")"; OUT=logs/single_V193.txt
HARD="010230310321012 010231301320102"
export OUT
one() { grep -q "word=$1 " $OUT || KMAX=9 NODELIM=1800 ./chainw 5 4 193 $1 2>/dev/null | grep -E "^(SAT|UNSAT|FOUND|TIMEOUT)" >> $OUT; }
export -f one
for w in $(cat words4.txt); do grep -q "word=$w " $OUT && continue; case " $HARD " in *" $w "*) continue;; esac; echo $w; done | xargs -P 2 -I{} bash -c 'one {}'
./run_timeouts.sh 15 600 2
kill -CONT $(pgrep -f "chainw 5 4 193 -e 16")
