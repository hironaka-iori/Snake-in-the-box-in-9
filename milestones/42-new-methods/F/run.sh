#!/bin/bash
# F: forced-invariant surgery annealing. Usage: run.sh CFG  (loops 600 s runs until STOP file or deadline)
# CFG: A k4L36  B k4L44  C k3L24  D k4L30
cd "$(dirname "$0")"; mkdir -p logs
CFG=$1; DEAD=${DEADLINE:-0}
case $CFG in A) K=4;L=36;; B) K=4;L=44;; C) K=3;L=24;; D) K=4;L=30;; E) K=5;L=60;; esac
i=0
while [ ! -f STOP ]; do
  [ $DEAD -gt 0 ] && [ $(date +%s) -gt $DEAD ] && break
  s=$(( $(date +%s%N) % 1000000007 + i )); i=$((i+1))
  T=0.$((65 + 25*(i%2))); b=$((4 + i%2))
  ./bin/surgF -s $s -steps 100000000000 -t 600 -r 186 -b $b -T0 $T -T1 $T -k $K -L $L -g 1 -o logs/$CFG.txt
done
