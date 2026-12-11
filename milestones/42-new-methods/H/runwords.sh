#!/bin/bash
# usage: runwords.sh D L V wordsfile outlog [P] [timeout]
# runs fchain on every word (all S), one line per word into outlog (resumable: skips logged words)
D=$1; L=$2; V=$3; WF=$4; OUT=$5; P=${6:-4}; TO=${7:-0}
touch "$OUT"
comm -23 <(sort -u "$WF") <(awk '{print $1}' "$OUT" | sort -u) | \
 xargs -P "$P" -I{} bash -c 'w={}; if [ '"$TO"' -gt 0 ]; then r=$(timeout '"$TO"' ./fchain '"$D $L"' $w '"$V"' -1 0 1 1); rc=$?; else r=$(./fchain '"$D $L"' $w '"$V"' -1 0 1 1); rc=$?; fi;
  if [ $rc -eq 124 ]; then echo "$w TIMEOUT"; else s=$(echo "$r" | grep -m1 ^SOL | cut -d" " -f2-); d=$(echo "$r" | grep ^DONE); echo "$w ${d#DONE } SOL: $s"; fi' >> "$OUT"
