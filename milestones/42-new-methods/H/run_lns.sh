#!/bin/bash
# Exact window neighbourhoods of all Q6xQ3 seeds at V=193 (192 edges). Resumable (logs skip done keys).
cd "$(dirname "$0")"
nice -n 5 python3 lns2.py q6q3_seeds.txt 4 1,3,5 193 logs/lns2_W4_V193.txt 2 600 >> logs/lns_found.txt
nice -n 5 python3 lns2.py q6q3_seeds.txt 5 2,4,6 193 logs/lns2_W5_V193.txt 2 600 >> logs/lns_found.txt
nice -n 5 python3 lns.py q6q3_seeds.txt 6 193 logs/lns_W6_V193.txt 2 900 >> logs/lns_found.txt
nice -n 5 python3 lns.py q6q3_seeds.txt 7 193 logs/lns_W7_V193.txt 2 1800 >> logs/lns_found.txt
