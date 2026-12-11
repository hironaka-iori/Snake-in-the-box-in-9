#!/bin/bash
# second pass: re-decide TIMEOUT words of enumeration L with a larger CPU limit (resumable)
cd "$(dirname "$0")"; L=$1; LIM=${2:-600}; P=${3:-2}; OUT=logs/timeouts_L${L}_lim$LIM.txt; touch $OUT
export OUT LIM
one() { grep -q "word=$1 " $OUT || KMAX=9 NODELIM=$LIM ./chainw 5 4 193 $1 2>/dev/null | grep -E "^(SAT|UNSAT|FOUND|TIMEOUT)" >> $OUT; }
export -f one
grep -h "^TIMEOUT" logs/enum_L${L}_V193_s*.txt | awk '{print $2}' | sed 's/word=//' | sort -u | xargs -P $P -I{} bash -c 'one {}'
