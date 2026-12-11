#!/bin/bash
cd "$(dirname "$0")"
while pgrep -f "chainw 5 4 193 -e 15" >/dev/null; do sleep 60; done
KMAX=9 NODELIM=10 ./run_enum.sh 16 193 2
