#!/bin/bash
cd "$(dirname "$0")/../.."
run(){ f=logs/newmethod/sw2_$$_$RANDOM.log; bin/sym2b -t 120 -perm 3,1,4,0,2,5,6,7,8 -x 34 -r 190 -o logs/newmethod/sweep2.out -v "$@" > $f 2>&1; echo "$* :: $(grep "^cyc" $f | awk '{print $2}' | sort | uniq -c | tr '\n' ' ') :: $(grep '^cyc c=2 ' $f | awk '{print $3}' | sort | uniq -c | tail -4 | tr '\n' ' ') | $(tail -1 $f | cut -d' ' -f2-6,12,14)"; rm -f $f; }
job(){ for T in 1.4 1.6 1.8; do for b in 4 6; do run -s $1 -b $b -T $T -T1 $T -per 1e6 $2; done; done; }
job 1 -pin > logs/newmethod/sweep2_a.txt &
job 2 "" > logs/newmethod/sweep2_b.txt &
wait
