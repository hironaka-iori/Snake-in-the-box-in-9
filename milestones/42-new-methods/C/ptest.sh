#!/bin/bash
# ptest.sh NAME SECONDS args... : level-2 Q9 runs, prints mean/max score
cd "$(dirname "$0")"; N=$1; T=$2; shift 2
./bin/nrpa -n 9 -l 2 -s 7 -r 999 -o logs/pt_$N.log -t $T "$@"
grep ^RUN logs/pt_$N.log | sed 's/.*score=\([0-9]*\).*/\1/' | awk -v n=$N '{s+=$1; if($1>m)m=$1; c++} END{printf "%s runs=%d mean=%.2f max=%d\n",n,c,s/c,m}'
