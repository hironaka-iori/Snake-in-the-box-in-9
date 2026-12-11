import sys
from bankdec import B, dec
cache={}
for line in open('blocks_h5.txt'):
    a,b=line.split(); cache[int(a)]=int(b)
def canon(word):  # word: list of axis letters for window; k = len+1
    k=len(word)+1; best=None
    for w in (word, word[::-1]):
        lab={}; key=k
        for x in w: key=key*8+lab.setdefault(x,len(lab))
        best=key if best is None or key<best else best
    return best
idx=int(sys.argv[1]); w,segs,_=dec(B[idx]); w=[int(x) for x in w]
for a in range(len(segs)):
    for b in range(a+1,min(len(segs),a+9)):
        key=canon(w[a:b]); s=sum(segs[a:b+1])
        if key in cache and s>cache[key]: print("VIOLATION",a,b,w[a:b],segs[a:b+1],s,cache[key])
print("done")
