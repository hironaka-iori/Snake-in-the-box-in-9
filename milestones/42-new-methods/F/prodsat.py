#!/usr/bin/env python3
"""Exact vertex-set SAT for a snake (induced path) in Q_n with a cap on 'light' crossings.
Usage: prodsat.py n V K Lc [timeout_s] [solver]
 y_v: vertex chosen. Chosen vertices have 1..2 chosen neighbours, exactly 2 ends, >= V vertices,
 induced edges along the K light coordinates (0..K-1) <= Lc (Lc<0: no cap). Endpoint fixed at 0.
 Cycles are removed lazily: an all-chosen induced cycle C gets clause OR(~y in C) | OR(y in N(C))."""
import sys, time, itertools
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
n, V, K, Lc = map(int, sys.argv[1:5]); TO = float(sys.argv[5]) if len(sys.argv) > 5 else 600
sname = sys.argv[6] if len(sys.argv) > 6 else 'cadical153'
N = 1 << n; pool = IDPool()
y = [pool.id(('y', v)) for v in range(N)]; end = [pool.id(('e', v)) for v in range(N)]
cl = []
nb = [[v ^ (1 << k) for k in range(n)] for v in range(N)]
for v in range(N):
    cl.append([-y[v]] + [y[w] for w in nb[v]])
    for a, b, c in itertools.combinations(nb[v], 3): cl.append([-y[v], -y[a], -y[b], -y[c]])
    cl.append([-end[v], y[v]])
    for a, b in itertools.combinations(nb[v], 2): cl.append([-end[v], -y[a], -y[b]])
    for a in nb[v]: cl.append([-y[v], end[v], -y[a]] + [y[w] for w in nb[v] if w != a])
cl += CardEnc.equals(lits=end, bound=2, vpool=pool, encoding=EncType.seqcounter).clauses
cl += CardEnc.atleast(lits=y, bound=V, vpool=pool, encoding=EncType.seqcounter).clauses
if Lc >= 0:
    el = []
    for v in range(N):
        for k in range(K):
            w = v ^ (1 << k)
            if w > v:
                e = pool.id(('l', v, w)); el.append(e); cl.append([-y[v], -y[w], e])
    cl += CardEnc.atmost(lits=el, bound=Lc, vpool=pool, encoding=EncType.seqcounter).clauses
cl.append([end[0]])
t0 = time.time(); S = Solver(name=sname, bootstrap_with=cl); it = 0
while True:
    it += 1
    r = S.solve()
    if not r: print(f"UNSAT n={n} V={V} K={K} Lc={Lc} iters={it} t={time.time()-t0:.1f}"); break
    m = set(l for l in S.get_model() if l > 0); ch = [v for v in range(N) if y[v] in m]
    chs = set(ch); seen = set(); path = None; cuts = 0
    for s0 in ch:
        if s0 in seen: continue
        comp = []; st = [s0]; seen.add(s0)
        while st:
            u = st.pop(); comp.append(u)
            for w in nb[u]:
                if w in chs and w not in seen: seen.add(w); st.append(w)
        if 0 in comp: path = comp; continue
        nbr = {w for u in comp for w in nb[u]} - set(comp)
        S.add_clause([-y[u] for u in comp] + [y[w] for w in nbr]); cuts += 1
    if cuts == 0:
        # order the path
        seq = [0]; prev = None
        while True:
            nx = [w for w in nb[seq[-1]] if w in chs and w != prev]
            if not nx: break
            prev = seq[-1]; seq.append(nx[0])
        print(f"SAT n={n} verts={len(seq)} edges={len(seq)-1} iters={it} t={time.time()-t0:.1f} :", *seq); break
    if time.time() - t0 > TO: print(f"TIMEOUT iters={it} t={time.time()-t0:.1f}"); break
    sys.stdout.flush()
