#!/bin/bash
cd "$(dirname "$0")"
for c in A B C D E G H; do [ -f logs/$c.txt ] || continue
 echo "$c runs=$(grep -c END logs/$c.txt) best=$(grep -o "edges=[0-9]*" logs/$c.txt | cut -d= -f2 | sort -n | tail -1) hist: $(grep END logs/$c.txt | grep -o "best_edges=[0-9]*" | cut -d= -f2 | sort -n | uniq -c | tr '\n' ' ')"; done
