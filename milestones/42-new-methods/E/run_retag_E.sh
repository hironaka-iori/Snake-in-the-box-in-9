#!/bin/bash
# Coordinator-assigned shadow r=4 L=192 retag runs (set13/set14 in B/retag_sets.txt). Resumable: re-run after restart.
cd "$(dirname "$0")/../B"
TAGS=104:5 SHADOW_LOG=shadow_192_4_retag_e.txt setsid nohup python3 shadow_sat.py 192 4 14400 0 1 >> ../E/logs/shadow4_retag_e.out 2>&1 < /dev/null &
TAGS=120:6,106:8,102:5,85:8,89:8,90:5 SHADOW_LOG=shadow_192_4_retag_e2.txt setsid nohup python3 shadow_sat.py 192 4 14400 0 1 >> ../E/logs/shadow4_retag_e2.out 2>&1 < /dev/null &
