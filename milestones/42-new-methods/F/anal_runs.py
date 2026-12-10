import sys, collections, glob
from load import *
from stats import prof
from stats2 import deg_profile
from canon import canon
bc={canon(s) for s in bank()}
def fam(s):
    p=prof(s)
    if p['light4']<=24: return "Q5xQ4"
    if sum(p['cnt'][:3])<=14: return "Q6xQ3"
    return "other(l3=%d,l4=%d)"%(sum(p['cnt'][:3]),p['light4'])
for f in sorted(glob.glob('logs/[A-H].txt')):
    best={}
    for line in open(f):
        if not line.startswith('BEST'): continue
        s=[int(t) for t in line.split(':',1)[1].split()]
        best[canon(s)]=s
    top=sorted(best.values(),key=len,reverse=True)[:5]
    print(f, [(len(s)-1, fam(s), prof(s)['cnt'], 'inbank' if canon(s) in bc else 'new') for s in top])
