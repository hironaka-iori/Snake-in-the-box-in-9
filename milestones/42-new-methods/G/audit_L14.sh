#!/bin/bash
# Reproduce W2..W5 and "0 words survive for L<=14 at 193 vertices" from an EMPTY window cache (~30 s).
# NOLF=1 disables the LF_r fibre cap (gives identical window maxima, ~45 s).
cd "$(dirname "$0")"; gcc -O3 -march=native -o chainw_audit chainw.c || exit 1
C=$(mktemp); rm -f $C
for L in $(seq 1 14); do CACHE=$C COUNTONLY=1 KMAX=5 ./chainw_audit 5 4 193 -e $L 2>&1 | grep -E "^W\[|ENUMDONE"; done
echo "window cache written to $C:"; python3 deckey.py $C
