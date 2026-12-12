#!/bin/bash
# after run_lns.sh ends: rerun the W=7 TIMEOUT instances with a 7200 s limit (1 process)
cd "$(dirname "$0")"
while pgrep -f run_lns.sh >/dev/null; do sleep 60; done
grep TIMEOUT logs/lns_W7_V193.txt | awk '{print $2}' > logs/w7_timeouts.txt
ONLY=logs/w7_timeouts.txt nice -n 5 python3 lns.py q6q3_seeds.txt 7 193 logs/lns_W7_rerun7200_V193.txt 1 7200 >> logs/lns_found.txt
