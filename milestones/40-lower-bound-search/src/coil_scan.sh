#!/bin/bash
# Symmetric coil census: sym2 in closed-state (coil) mode with bonus CB over involution classes K:J.
# usage (from milestones/40-lower-bound-search): src/coil_scan.sh SECONDS SEED "K:J ..." [CB] ; summary: logs/newmethod/coil_summary.txt
cd "$(dirname "$0")/.."
mkdir -p logs/newmethod bin
[ -x bin/sym2c ] || gcc -O3 -march=native -o bin/sym2c src/sym2.c -lm
SEC=$1; SEED=$2; CLASSES=$3; CB=${4:-4}
for kj in $CLASSES; do k=${kj%:*}; j=${kj#*:}
  perm=$(python3 -c "
k=$k; p=list(range(9))
for i in range(k): p[2*i],p[2*i+1]=2*i+1,2*i
print(','.join(map(str,p)))")
  x=$(python3 -c "print(sum(1<<(2*$k+i) for i in range($j)))")
  f=logs/newmethod/coil_${k}_${j}_$SEED.err
  bin/sym2c -s $SEED -t $SEC -perm $perm -x $x -c 2 -b 6 -T 2.0 -cb $CB -cmin 190 -vmin 400 -r 192 -o logs/newmethod/coil_found.out 2> $f
  echo "k=$k j=$j seed=$SEED cb=$CB | $(grep '^t .* coil ' $f | tail -2 | tr '\n' ';') | $(tail -1 $f | cut -d' ' -f6-9,13-15)" >> logs/newmethod/coil_summary.txt
  rm -f $f
done
