#!/bin/bash
# symdef batch.  usage (from milestones/40-lower-bound-search):
#   setsid nohup src/symdef_run.sh IDX SECONDS REPORT "K:J ..." "MU ..." [NRUNS] > /dev/null 2>&1 < /dev/null &
# One stream; each run picks a class K:J (K transpositions, J flipped fixed coordinates), MU, beta, T
# at random from the lists.  Summary lines: logs/newmethod/symdef_summary.txt; snakes: logs/newmethod/symdef_found.out
cd "$(dirname "$0")/.."
mkdir -p logs/newmethod bin
[ -x bin/symdef2 ] || gcc -O3 -march=native -o bin/symdef2 src/symdef.c -lm
IDX=$1; SEC=$2; REP=$3; read -a CL <<< "$4"; read -a MUS <<< "$5"; NR=${6:-100000}
for r in $(seq 1 $NR); do
  s=$((IDX*100000+r)); kj=${CL[$((RANDOM % ${#CL[@]}))]}; mu=${MUS[$((RANDOM % ${#MUS[@]}))]}; k=${kj%:*}; j=${kj#*:}
  bt=$(python3 -c "import random;print(random.choice(['6 2.0','6 1.8','5 1.8','6 2.2']))")
  perm=$(python3 -c "
import random
k=$k; c=list(range(9)); random.shuffle(c); p=list(range(9))
for i in range(k): p[c[2*i]],p[c[2*i+1]]=c[2*i+1],c[2*i]
print(','.join(map(str,p)), sum(1<<c[2*k+i] for i in range($j)))")
  set -- $perm $bt
  bin/symdef2 -s $s -t $SEC -perm $1 -x $2 -b $3 -T $4 -mu $mu -r $REP -o logs/newmethod/symdef_found.out 2> logs/newmethod/symdef_$s.err
  echo "$s k=$k j=$j mu=$mu b=$3 T=$4 | $(grep -c '^t .* single' logs/newmethod/symdef_$s.err) $(grep '^t .* single' logs/newmethod/symdef_$s.err | tail -3 | tr '\n' ';') | $(tail -1 logs/newmethod/symdef_$s.err | cut -d' ' -f2-4,15-)" >> logs/newmethod/symdef_summary.txt
  rm -f logs/newmethod/symdef_$s.err
done
