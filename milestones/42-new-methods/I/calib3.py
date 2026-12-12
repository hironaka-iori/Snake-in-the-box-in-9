import sys, time
sys.path.insert(0, 'milestones/42-new-methods/I')
from hyb import Hyb, is_snake
from pysat.solvers import Cadical195
n,k,w,N,q4=map(int,sys.argv[1:6])
t0=time.time(); e=Hyb(n,k,w,N,q4=bool(q4)); te=time.time()-t0
s=Cadical195(bootstrap_with=e.cls)
r=s.solve()
out=f"n={n} k={k} w={w} N={N} q4={q4} vars={e.nv} cls={len(e.cls)} res={'SAT' if r else 'UNSAT'} enc={te:.1f} t={time.time()-t0:.1f}"
if r:
    seq=e.decode(s.get_model()); out+=f" snake={is_snake(seq)} edges={len(seq)-1}"
print(out, flush=True)
