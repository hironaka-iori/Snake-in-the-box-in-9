#!/bin/bash
# precompute exact window maxima for all canonical words with r = R0..RMAX segments; P independent shards,
# each shard walks r upward without a barrier (resumable: results go to the shared cache blocks_h5.txt)
cd "$(dirname "$0")"; R0=${1:-7}; RMAX=${2:-9}; P=${3:-3}
for s in $(seq 0 $((P-1))); do
  ( for r in $(seq $R0 $RMAX); do WLIM=${WLIM:-60} KMAX=$RMAX ./chainw 5 4 0 -w $r $P $s >> logs/windows_r$r.txt 2>>logs/windows_r${r}_err.txt; done ) &
done
wait
