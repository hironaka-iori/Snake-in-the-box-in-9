#!/bin/bash
# Q8 calibration: stochastic beam + exact endgame at depth E
cd "$(dirname "$0")"
for s in $(seq 101 116); do
  ./beam n=8 W=30000 E=66 ET=6000 NL=300000 target=98 report=97 out=logs/q8_eg.txt a=1 b=0.3 noise=1 seed=$s > logs/q8_eg_$s.err 2>&1
done
