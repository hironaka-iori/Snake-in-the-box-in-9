#!/bin/bash
# worker W: loops forever: random order>=3 screw map class of Q9, soft-symmetry snakepit run.
cd "$(dirname "$0")"; W=$1; SECS=${2:-600}; mkdir -p logs/orb9
while true; do
  line=$(shuf -n1 ${CASES:-cases9.txt}); set -- $line; K=$1; p=$2; x=$3; typ=$4
  mu=$(shuf -n1 -e 0.15 0.3 0.5 0.8); seed=$RANDOM$RANDOM
  fin=$(./orbsnake -n 9 -perm $p -x $x -s $seed -t $SECS -mu $mu -b 10 -ns 4 -T 1.0 -T1 0.3 -r 188 -o logs/orb9/found_$W.txt 2>&1 | grep done)
  echo "$K $typ $p $x mu=$mu seed=$seed $fin" >> logs/orb9/summary_$W.txt
done
