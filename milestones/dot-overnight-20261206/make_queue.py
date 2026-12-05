import json,itertools as it
from pathlib import Path
D={int(k):v for k,v in json.loads(Path('donors.json').read_text()).items()}
NB=[[v^(1<<b) for b in range(8)] for v in range(256)]
P=lambda v:v.bit_count()%2
def shape(a):
 def word(a):
  m={};return tuple(m.setdefault(i^j,len(m)) for i,j in zip(a,a[1:]))
 return min(word(a),word(a[::-1]))
old={shape(p[o:o+93]) for p in D.values() for o in range(5)}
def arms(seed):
 done={tuple(seed)};q=[tuple(seed)]
 for x in q:
  s=set(x)
  for end,tip in enumerate((x[0],x[-1])):
   for v in NB[tip]:
    if v in s or sum(w in s for w in NB[v])!=1:continue
    p=(v,)+x if end==0 else x+(v,)
    if p not in done:done.add(p);q.append(p)
 return q
def returns(holes):
 paths=[]
 for n in range(3,len(holes)+1):
  for combo in it.combinations(holes,n):
   s=set(combo);adj={v:[u for u in NB[v] if u in s] for v in s}
   ep=sorted(v for v in adj if len(adj[v])==1)
   if len(ep)!=2 or any(len(a) not in [1,2] for a in adj.values()):continue
   p=[ep[0]]
   while nxt:=[v for v in adj[p[-1]] if v not in p]:p.append(nxt[0])
   if len(p)==n:paths.append(p)
 return paths
queue=[];scan=[]
labels=[(d,91,o) for d in (59,49,30,69,73) for o in (5,0,4,1,3,2) if (d,o)!=(59,5)]+[(59,90,6)]
labels.insert(0,labels.pop())
for d,n,o in labels:
 seed=D[d][o:o+n+1]
 q=arms(seed);cnt=0;auto=0;skipped=[]
 for run_idx,run in enumerate(q):
  if any(shape(run[i:i+93]) in old for i in range(len(run)-92)):
   auto+=1;continue
  holes=[v for v in range(256) if not set([v,*NB[v]]).intersection(run)]
  if len(holes)>18:skipped.append({'run':run_idx,'holes':len(holes)});continue
  for r_idx,ret in enumerate(returns(holes)):
   for mask,k in it.product((1,2,3),(0,1)):
    pts=[v for j,v in enumerate((run[0],run[-1])) if mask>>j&1]
    tips=[v for v in (run[0],run[-1]) if v not in pts]
    if any(P(v)!=k for v in tips):continue
    queue.append(dict(label=f'd{d}-n{n}-o{o}-r{run_idx}-c{r_idx}-m{mask}-p{k}',run=list(run),ret=ret,ports=pts+[ret[0],ret[-1]],nativeTips=tips,p=k,target=192))
    cnt+=1
 scan.append(dict(donor=d,n=n,offset=o,native_runs=len(q),inherited_92=auto,large_holes_skipped=skipped,labelled_single_return_cases=cnt))
Path('wider.json').write_text(json.dumps(queue))
Path('wider-scope.json').write_text(json.dumps(scan,indent=2))
print(len(queue),len(scan),max(x['labelled_single_return_cases'] for x in scan))
