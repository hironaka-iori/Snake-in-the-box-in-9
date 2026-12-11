import sys
def check(p, n=9, heavy=5):
    s=set(p); assert len(s)==len(p), "repeat"
    pos={v:i for i,v in enumerate(p)}
    for i in range(len(p)-1):
        x=p[i]^p[i+1]; assert x and x&(x-1)==0, "not edge"
    for v in p:
        for b in range(n):
            u=v^(1<<b)
            if u in pos: assert abs(pos[u]-pos[v])==1, "chord"
    light=sum(1 for i in range(len(p)-1) if (p[i]^p[i+1])>=(1<<heavy))
    return len(p), light
for line in sys.stdin:
    p=[int(x) for x in line.split()]
    print("vertices=%d light_edges=%d induced=OK"%check(p))
