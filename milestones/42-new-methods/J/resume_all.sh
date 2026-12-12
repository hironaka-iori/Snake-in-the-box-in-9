#!/bin/bash
# Restart-safe launcher for all J runs (idempotent: skips running jobs; logs make reruns skip done work).
cd "$(dirname "$0")"
python3 -c "import pysat" 2>/dev/null || pip install -q python-sat
pgrep -f "sweep2.py 40" >/dev/null || setsid nohup python3 sweep2.py 40 60 4 >> logs/sweep2_L40.out 2>&1 < /dev/null &
[ -f logs/align20.json ] || nice python3 align.py 20 logs/align20.json
pgrep -f "cross.py logs/align20.json 40" >/dev/null || setsid nohup nice python3 cross.py logs/align20.json 40 30 1 0 >> logs/cross_L40.out 2>&1 < /dev/null &
pgrep -f autocommit.sh >/dev/null || setsid nohup ./autocommit.sh 1800 >/dev/null 2>&1 < /dev/null &
sleep 1; pgrep -af "sweep2|cross.py"
