"""All Q6 snakes on three prescribed native runs, counted up to reversal."""
from pathlib import Path
from collections import Counter
import json

HERE=Path(__file__).resolve().parent
native={1,3,2,4,20,22,13,29}
required=native|{33,34,36,54}
adj=[{v^(1<<i) for i in range(6)} for v in range(64)]
counts=Counter()
longest={}


def record(S):
    ends=[v for v in S if len(adj[v]&S)==1]
    if len(ends)!=2 or any(len(adj[v]&S) not in (1,2) for v in S):
        return
    p=[min(ends)]
    while p[-1]!=max(ends):
        u,=(adj[p[-1]]&S)-set(p[-2:])
        p.append(u)
    if len(p)!=len(S):
        return
    assert len(p)==len(set(p)) and all(((u^v).bit_count()==1)==(j+1==i)
                                       for i,u in enumerate(p) for j,v in enumerate(p[:i]))
    assert not S&{32,35} and not {37,45}<=S
    k=','.join(str(v) for v in (37,38,45,61) if v in S)
    counts[k]+=1
    if len(p)>len(longest.get(k,[])):
        longest[k]=p


def search(S,R):
    if not R:
        record(S)
        return
    v=max(R,key=lambda u:len(adj[u]&R))
    rest=R-{v}
    search(S,rest)
    fixed=S|{v}
    free={u for u in rest if len(adj[u]&fixed)<=2 and
          all(len(adj[x]&fixed)<2 for x in adj[u]&fixed)}
    search(fixed,free)


if __name__=='__main__':
    free={u for u in set(range(32,64))-required if len(adj[u]&required)<=2 and
          all(len(adj[x]&required)<2 for x in adj[u]&required)}
    search(required,free)
    out=[dict(selected=k,count=counts[k],maximum=len(p)-1,vertices=p) for k,p in sorted(longest.items())]
    print([(r['selected'],r['count'],r['maximum']) for r in out])
    (HERE/'six.json').write_bytes((json.dumps(out,indent=1)+'\n').encode())
