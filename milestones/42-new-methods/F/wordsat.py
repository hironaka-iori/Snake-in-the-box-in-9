#!/usr/bin/env python3
"""Exact SAT: does Q9 contain a snake with >= V vertices whose light structure (axes 0-3) is the
light-crossing multigraph c of the given light word w (letters 0-3), with heavy fibres Q5 (axes 4-8)?
Usage: wordsat.py WORD V [timeout_s]
Model (vertex-set, all exact for this light structure):
  y[v]; each chosen vertex has 1-2 chosen nbrs; exactly 2 ends; >= V vertices;
  for every Q4 edge {f,g}: #{x : y[x,f] & y[x,g]} == c(f,g) (0 -> pairwise exclusion);
  for every fibre f: (#vertices - #heavy induced edges) == k_f, the number of visits of f by the word;
  an end at vertex 0 (fibre f0 = 0; heavy translation) and an end in fibre f_m.
  Cycles are removed lazily (all-chosen component C: OR ~y[C] | OR y[N(C)]).
SAT => a snake with light multigraph c (any word with the same c); UNSAT => none exists for c."""
import sys, time, itertools, collections
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
def build(word, V):
    n=9; N=512; pool=IDPool()
    fib=[0]
    for a in word: fib.append(fib[-1]^(1<<int(a)))
    c=collections.Counter(); k=collections.Counter(fib)
    for i in range(len(word)): c[frozenset((fib[i],fib[i+1]))]+=1
    y=[pool.id(('y',v)) for v in range(N)]; end=[pool.id(('e',v)) for v in range(N)]
    nb=[[v^(1<<b) for b in range(n)] for v in range(N)]
    cl=[]
    for v in range(N):
        cl.append([-y[v]]+[y[w] for w in nb[v]])
        for a,b,d in itertools.combinations(nb[v],3): cl.append([-y[v],-y[a],-y[b],-y[d]])
        cl.append([-end[v],y[v]])
        for a,b in itertools.combinations(nb[v],2): cl.append([-end[v],-y[a],-y[b]])
        for a in nb[v]: cl.append([-y[v],end[v],-y[a]]+[y[w] for w in nb[v] if w!=a])
    cl+=CardEnc.equals(lits=end,bound=2,vpool=pool,encoding=EncType.seqcounter).clauses
    cl+=CardEnc.atleast(lits=y,bound=V,vpool=pool,encoding=EncType.kmtotalizer).clauses
    # light structure
    for f in range(16):
        for b in range(4):
            g=f^(1<<b)
            if g<f: continue
            cc=c.get(frozenset((f,g)),0)
            if cc==0:
                for x in range(32): cl.append([-y[(x<<4)|f],-y[(x<<4)|g]])
            else:
                el=[]
                for x in range(32):
                    u,w=(x<<4)|f,(x<<4)|g; e=pool.id(('l',u,w)); el.append(e)
                    cl+= [[-u_ for u_ in (y[u],y[w])]+[e],[-e,y[u]],[-e,y[w]]]
                cl+=CardEnc.equals(lits=el,bound=cc,vpool=pool,encoding=EncType.kmtotalizer).clauses
    # fibre component counts: sum y + sum ~h == k_f + #heavy edges
    for f in range(16):
        ys=[y[(x<<4)|f] for x in range(32)]; nh=[]
        for x in range(32):
            for b in range(5):
                x2=x^(1<<b)
                if x2<x: continue
                u,w=(x<<4)|f,(x2<<4)|f; h=pool.id(('h',u,w))
                cl+=[[-y[u],-y[w],h],[-h,y[u]],[-h,y[w]]]; nh.append(-h)
        cl+=CardEnc.equals(lits=ys+nh,bound=k[f]+len(nh),vpool=pool,encoding=EncType.kmtotalizer).clauses
    cl.append([end[0]])
    cl.append([end[(x<<4)|fib[-1]] for x in range(32) if (x<<4)|fib[-1]!=0])
    return cl,y,nb,fib
def solve(word,V,TO):
    cl,y,nb,fib=build(word,V); t0=time.time()
    S=Solver(name='cadical153',bootstrap_with=cl); it=0
    while True:
        it+=1
        r=S.solve()
        if not r: return "UNSAT",it,time.time()-t0,None
        m=S.get_model(); chs={v for v in range(512) if m[y[v]-1]>0}
        seen=set(); cuts=0
        for s0 in chs:
            if s0 in seen: continue
            comp=[]; st=[s0]; seen.add(s0)
            while st:
                u=st.pop(); comp.append(u)
                for w in nb[u]:
                    if w in chs and w not in seen: seen.add(w); st.append(w)
            if 0 in comp: continue
            nbr={w for u in comp for w in nb[u]}-set(comp)
            S.add_clause([-y[u] for u in comp]+[y[w] for w in nbr]); cuts+=1
        if cuts==0:
            seq=[0]; prev=None
            while True:
                nx=[w for w in nb[seq[-1]] if w in chs and w!=prev]
                if not nx: break
                prev=seq[-1]; seq.append(nx[0])
            return "SAT",it,time.time()-t0,seq
        if time.time()-t0>TO: return "TIMEOUT",it,time.time()-t0,None
if __name__=="__main__":
    w=sys.argv[1]; V=int(sys.argv[2]); TO=float(sys.argv[3]) if len(sys.argv)>3 else 3600
    st,it,t,seq=solve(w,V,TO)
    print(st,"word="+w,"V=%d"%V,"iters=%d"%it,"t=%.1f"%t,(": "+" ".join(map(str,seq))) if seq else "")
