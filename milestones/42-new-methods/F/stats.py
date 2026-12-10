import collections, sys
from load import *
def trans(s): return [(s[i]^s[i+1]).bit_length()-1 for i in range(len(s)-1)]
def prof(s):
    t = trans(s); c = collections.Counter(t)
    cnt = sorted([c.get(i,0) for i in range(9)])
    order = sorted(range(9), key=lambda i: c.get(i,0))
    light = order[:4]; lmask = sum(1<<i for i in light)
    fib = [v & lmask for v in s]
    occ = sorted(collections.Counter(fib).values(), reverse=True)
    segs = 1 + sum(1 for x in t if x in light)
    # max run length of heavy moves
    runs=[];r=0
    for x in t:
        if x in light: runs.append(r); r=0
        else: r+=1
    runs.append(r)
    return dict(n=len(s)-1, cnt=cnt, light4=sum(cnt[:4]), heavy_min=cnt[4], nfib=len(occ), occ=occ, maxrun=max(runs), segs=segs, enddist=bin(s[0]^s[-1]).count('1'))
if __name__=="__main__":
    B=bank(); O=others()
    print("bank",len(B),"others",len(O), collections.Counter(len(s)-1 for s in O))
    for name,S in (("bank",B),("coil",[coil()+[coil()[0]]]),("others",O)):
        P=[prof(s) for s in S]
        print("==",name)
        for k in ("light4","heavy_min","nfib","maxrun","segs","enddist"):
            print(k, sorted(collections.Counter(p[k] for p in P).items()))
        print("cnt0..3", [sorted(collections.Counter(p['cnt'][i] for p in P).items()) for i in range(5)])
        print("occ max", sorted(collections.Counter(p['occ'][0] for p in P).items()), "occ min", sorted(collections.Counter(p['occ'][-1] for p in P).items()))
