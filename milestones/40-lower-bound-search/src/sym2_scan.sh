#!/bin/bash
# Scan all conjugacy classes of involutions of Q9 (k transpositions, j flipped fixed coordinates)
# with sym2: usage (from milestones/40-lower-bound-search): src/sym2_scan.sh SECONDS SEED0 "CLASSES" [extra sym2 args]
# CLASSES: list of k:j pairs.  Appends one line per run to logs/newmethod/scan_summary.txt
cd "$(dirname "$0")/.."
mkdir -p logs/newmethod bin
[ -x bin/sym2c ] || gcc -O3 -march=native -o bin/sym2c src/sym2.c -lm
SEC=$1; SEED=$2; CLASSES=$3; shift 3
for kj in $CLASSES; do k=${kj%:*}; j=${kj#*:}
  perm=$(python3 -c "
k=$k; p=list(range(9))
for i in range(k): p[2*i],p[2*i+1]=2*i+1,2*i
print(','.join(map(str,p)))")
  x=$(python3 -c "print(sum(1<<(2*$k+i) for i in range($j)))")
  ct=2; [ $j -le 1 ] && ct=1
  f=logs/newmethod/scan_${k}_${j}_$SEED.err
  bin/sym2c -s $SEED -t $SEC -perm $perm -x $x -c $ct -b 6 -T 2.0 -r 190 -o logs/newmethod/scan_found.out "$@" 2> $f
  echo "k=$k j=$j seed=$SEED $* | $(tail -1 $f)" >> logs/newmethod/scan_summary.txt
done
