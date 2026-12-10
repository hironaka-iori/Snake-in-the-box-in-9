#!/bin/bash
# Production driver (resumable): bank-prefix seeded, diversity-penalised stochastic beam + exact endgame.
# Each run: random P (seed prefix length), K/lam (bank-window penalty), noise, seed; endgame at depth E on all W states.
cd "$(dirname "$0")"; mkdir -p logs/prod
TAG=${1:-p}; THREADS=${2:-4}
i=$(cat logs/prod/next_$TAG 2>/dev/null || echo 1)
while true; do
  echo $((i+1)) > logs/prod/next_$TAG
  RANDOM=$((i*7919 + $(printf %d "'$TAG")))
  Ps=(60 80 90 100 110 120 130); P=${Ps[$((RANDOM % 7))]}
  Ks=(20 24 32 40); K=${Ks[$((RANDOM % 4))]}
  lams=(0.3 1 3 10); lam=${lams[$((RANDOM % 4))]}
  nz=(0.3 0.5 1 2); noise=${nz[$((RANDOM % 4))]}
  bs=(0 0.3 1); b=${bs[$((RANDOM % 3))]}
  E=${E:-145}; W=${W:-20000}
  args="n=9 W=$W E=$E NL=5000000 init=bank_canon.txt P=$P K=$K lam=$lam a=1 b=$b noise=$noise seed=$i report=190 out=logs/prod/out_${TAG}_$i.txt"
  echo "$args" > logs/prod/run_${TAG}_$i.err
  OMP_NUM_THREADS=$THREADS timeout 1500 ./beam $args >> logs/prod/run_${TAG}_$i.err 2>&1
  if grep -qE "^BEST (19[2-9]|2[0-9][0-9]) " logs/prod/out_${TAG}_$i.txt 2>/dev/null; then
     python3 ../../40-lower-bound-search/src/check.py 9 logs/prod/out_${TAG}_$i.txt | grep -E "edges=19[2-9]" && echo "FOUND192 run $i" >> logs/prod/FOUND
  fi
  i=$((i+1))
done
