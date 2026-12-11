#!/bin/bash
# resumable: single-segment chains in Q5xQ4, every Q4 Hamiltonian path rep (words4.txt), target V vertices
# usage: run_single.sh V P   (P parallel jobs)
cd "$(dirname "$0")"; V=${1:-193}; P=${2:-3}; OUT=logs/single_V$V.txt; touch $OUT
export V OUT
one() { grep -q "word=$1 " $OUT || KMAX=9 ./chainw 5 4 $V $1 2>/dev/null | grep -E "^(SAT|UNSAT|FOUND)" >> $OUT; }
export -f one
xargs -P $P -I{} bash -c 'one {}' < words4.txt
