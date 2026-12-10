import collections
from load import *
from stats import trans
def fiberwalk(s, k=4):
    t=trans(s); c=collections.Counter(t)
    light=sorted(range(9), key=lambda i:c.get(i,0))[:k]
    lt=[x for x in t if x in light]
    # canonical: relabel by first use, min over reverse
    best=None
    for seq in (lt, lt[::-1]):
        lab={};o=[]
        for x in seq:
            lab.setdefault(x,len(lab)); o.append(lab[x])
        o=tuple(o); best=o if best is None or o<best else best
    # per fiber segments
    lmask=sum(1<<i for i in light)
    segs=collections.defaultdict(list); cur=None
    for v in s:
        f=v&lmask
        if f!=cur: segs[f].append(0); cur=f
        segs[f][-1]+=1
    return best, segs
if __name__=="__main__":
 B=bank()
 W=collections.Counter(); P=collections.Counter(); NS=collections.Counter()
 for s in B:
     w,segs=fiberwalk(s); W[w]+=1
     for f,l in segs.items(): P[tuple(sorted(l,reverse=True))]+=1; NS[len(l)]+=1
 print("distinct fiber walks", len(W)); 
 for w,c in W.most_common(8): print(c, len(w), ''.join(map(str,w)))
 print("segments per fiber", sorted(NS.items()))
 print("fiber partition top", P.most_common(15))
 cw,cs=fiberwalk(coil()+[coil()[0]]); print("coil walk",len(cw),''.join(map(str,cw)), {f:l for f,l in cs.items()})
 O=others(); WO=collections.Counter(fiberwalk(s)[0] for s in O); print("others distinct walks",len(WO),"shared with bank",sum(1 for w in WO if w in W))
