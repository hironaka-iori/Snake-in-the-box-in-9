#!/bin/bash
# worker: loops forever over random (perm type, target N) screw-annealing runs in Q9
cd "$(dirname "$0")"; W=$1; mkdir -p logs/q9
while true; do
  line=$(shuf -n1 perms9.txt); typ=${line% *}; p=${line#* }
  N=$(shuf -n1 -e 184 188 190 192); seed=$RANDOM$RANDOM
  out=$(./screwann 9 $p 12 120 240 $seed 2.0 0.5 0 $N 2>/dev/null)
  fin=$(echo "$out" | grep FINAL | awk '{print $2}')
  echo "$typ $N $seed $fin" >> logs/q9/summary_$W.txt
  echo "$out" | grep BEST | sed "s/^/$typ /" >> logs/q9/found_$W.txt
done
