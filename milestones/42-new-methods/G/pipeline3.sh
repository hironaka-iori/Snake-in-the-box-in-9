#!/bin/bash
cd "$(dirname "$0")"
while pgrep -f "chainw 5 4 193 -e 16" >/dev/null || pgrep -f pipeline2.sh >/dev/null; do sleep 60; done
./run_timeouts.sh 15 600 2
./run_timeouts.sh 16 600 2
