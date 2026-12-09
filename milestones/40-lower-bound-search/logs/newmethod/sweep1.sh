#!/bin/bash
cd "$(dirname "$0")/../.."
run(){ echo "$* :: $(bin/sym2 -t 60 -perm 3,1,4,0,2,5,6,7,8 -x 34 -r 189 -o logs/newmethod/sweep1.out "$@" 2>&1 | tail -1)"; }
job(){ for bt in "4 1.0" "4 1.3" "5 1.3" "8 1.3" "8 1.6" "6 1.15"; do set -- $bt; for s in $SEEDS; do run -s $s -b $1 -T $2; done; done; }
SEEDS="21 22" job > logs/newmethod/sweep1_a.txt &
SEEDS="23 24" job > logs/newmethod/sweep1_b.txt &
wait
