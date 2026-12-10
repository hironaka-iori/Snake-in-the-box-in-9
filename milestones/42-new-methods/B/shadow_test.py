import json,time,sys
from qsat import solve,check
bank=json.load(open('../../../work/bank9.json'))
def proj(v, ax): return (v & ((1 << ax) - 1)) | ((v >> (ax + 1)) << ax)
def up(p, ax, t): return (p & ((1 << ax) - 1)) | (t << ax) | ((p >> ax) << (ax + 1))
k=int(sys.argv[1]); ax=int(sys.argv[2]); L=int(sys.argv[3]); exact=int(sys.argv[4]); tl=float(sys.argv[5])
S=bank[k]['vertex_sequence']; sh=set(proj(u,ax) for u in S)
fixed={u:False for u in range(512) if proj(u,ax) not in sh}
extra=None
if exact:
    extra=lambda pool,s: [[s[up(p,ax,0)], s[up(p,ax,1)]] for p in sh]
t0=time.time(); st,p,it,c=solve(9,L,fixed,tl,extra=extra)
print(k,ax,L,'exact' if exact else 'subset',len(sh),st,it,c,round(time.time()-t0,1),len(p)-1 if p else None, check(9,p) if p else None, flush=True)
