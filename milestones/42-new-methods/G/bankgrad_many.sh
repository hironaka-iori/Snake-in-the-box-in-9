#!/bin/bash
cd "$(dirname "$0")"
for i in 2 3 5 10 20 31 44 60 73 100; do KS="9 7 5 3" TO=900 ./bankgrad.sh $i 192; done
