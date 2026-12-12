#!/bin/bash
# Method K production pipeline. Restart-safe: every phase skips instances already logged.
cd "$(dirname "$0")"
B=../../../work/bank9.json
NP=${NP:-4}
[ -x src/kcat ] || gcc -O3 -march=native -w -o src/kcat src/kcat.c
python3 -c "import pysat" 2>/dev/null || pip install -q python-sat
# phase 1: kcat catalogue, single + connected subsets up to 2 on heavy axes (>=10 O-runs); ceilings/UNSAT
python3 src/q9multi.py $B all 2,1 20 $NP          > logs/phase1.out 2>&1
# phase 2: SAT, all O-runs of (axis, side) released
python3 src/ksat.py $B all 120 $NP all            > logs/phase2.out 2>&1
# phase 3: SAT, all O-runs + one native connector
python3 src/ksat.py $B all 60 $NP conn1           > logs/phase3.out 2>&1
# phase 4: SAT, union of all O-runs of two (axis, side) pairs
python3 src/ksat.py $B all 120 $NP two            > logs/phase4.out 2>&1
# phase 5: SAT, all O-runs + two native connectors
python3 src/ksat.py $B all 60 $NP conn2           > logs/phase5.out 2>&1
echo PIPELINE_DONE >> logs/phase5.out
