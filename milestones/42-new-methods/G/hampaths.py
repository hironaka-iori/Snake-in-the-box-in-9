"""Hamiltonian paths of Q_m up to Aut(Q_m) x reversal. Prints one per line as fibre sequence."""
import sys, itertools
m=int(sys.argv[1]); N=1<<m
auts=[]
for perm in itertools.permutations(range(m)):
    for t in range(N):
        auts.append(lambda v,perm=perm,t=t: sum(((v>>i)&1)<<perm[i] for i in range(m))^t)
paths=[]
def dfs(p,used):
    if len(p)==N: paths.append(tuple(p)); return
    for i in range(m):
        w=p[-1]^(1<<i)
        if not used>>w&1: p.append(w); dfs(p,used|1<<w); p.pop()
for s in range(N): dfs([s],1<<s)
seen=set(); reps=[]
for p in paths:
    if p in seen: continue
    reps.append(p)
    for a in auts:
        q=tuple(a(v) for v in p); seen.add(q); seen.add(q[::-1])
print(len(paths),len(reps),file=sys.stderr)
for p in reps: print(' '.join(map(str,p)))
