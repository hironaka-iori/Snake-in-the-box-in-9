#!/bin/bash
# set8 retag driver (B): TL=14400 on r=4 TIMEOUT tags from high-k (66:131) shards 0-2.
# Starts from retag_b_tags.txt (comma list), appends each new TIMEOUT of those shards from
# logs/shadow_192_4.txt, and reruns shadow_sat.py with the extended TAGS (it skips tags already
# in logs/shadow_192_4_retag_b.txt). Exits when no tag is pending and the shard runs are gone.
cd "$(dirname "$0")"
TF=retag_b_tags.txt; RL=logs/shadow_192_4_retag_b.txt
while true; do
  python3 - <<'P'
tf='retag_b_tags.txt'
tags=[t for t in open(tf).read().replace('\n',',').split(',') if t.strip()]
owned={t for l in open('retag_sets.txt') if l.strip() and not l.startswith(('#','set8')) for f in l.split()[2:] for t in f.split(',') if ':' in t}
for l in open('logs/shadow_192_4.txt'):
    x=l.split()
    if len(x)>3 and x[2]=='r=4' and x[3]=='TIMEOUT':
        k,a=map(int,x[0].split(':'))
        if 66<=k<131 and (k*9+a)%40 in (0,1,2) and x[0] not in tags and x[0] not in owned: tags.append(x[0])
open(tf,'w').write(','.join(tags)+'\n')
P
  TAGS=$(tr -d '\n' < $TF)
  done_n=$( [ -f $RL ] && awk '{print $1}' $RL | sort -u | wc -l || echo 0)
  tot=$(echo "$TAGS" | tr ',' '\n' | grep -c .)
  if [ "$done_n" -ge "$tot" ]; then
    pgrep -f "shadow_sat.py 192 4 7200 [012] 40 66:131" >/dev/null || exit 0
    sleep 300; continue
  fi
  TAGS="$TAGS" SHADOW_LOG=shadow_192_4_retag_b.txt python3 shadow_sat.py 192 4 14400 0 1
done
