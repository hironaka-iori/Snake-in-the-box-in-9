import collections, itertools
from load import *
from stats import trans
def deg_profile(s):
    S=set(s); c=collections.Counter()
    for v in range(512):
        if v in S: continue
        c[sum(1 for k in range(9) if v^(1<<k) in S)]+=1
    return tuple(c.get(i,0) for i in range(6))
def light(s,k):
    c=collections.Counter(trans(s)); return sorted(range(9), key=lambda i:c.get(i,0))[:k]
def sub_occ(s, dims):
    # max occupancy of a subcube spanned by 'dims' free coords, over all 2^(9-len) cosets, best choice of dims
    best=(0,None)
    for D in itertools.combinations(range(9),dims):
        m=sum(1<<i for i in range(9) if i not in D)
        occ=collections.Counter(v&m for v in s)
        o=max(occ.values())
        if o>best[0]: best=(o,D)
    return best[0]
def ends(s):
    lm=sum(1<<i for i in light(s,4))
    # are ends in the same fiber? distance in light coords
    return bin((s[0]^s[-1])&lm).count('1'), bin((s[0]^s[-1])&~lm&511).count('1')
if __name__=="__main__":
 for name,S in (("bank",bank()),("others",others())):
     print("==",name,len(S))
     DP=[deg_profile(s) for s in S]
     for i in range(6): print(" nonsnake vertices with %d snake nbrs:"%i, sorted(collections.Counter(d[i] for d in DP).items()))
     print(" Q7 max occ", sorted(collections.Counter(sub_occ(s,7) for s in S).items()))
     print(" Q6 max occ", sorted(collections.Counter(sub_occ(s,6) for s in S).items()))
     print(" ends (light dist, heavy dist)", sorted(collections.Counter(ends(s) for s in S).items()))
 