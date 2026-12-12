#!/usr/bin/env python3
"""Max size of an induced linear forest (induced subgraph with max degree <= 2 and no cycle) in Q_m.
Any snake meets every Q_m subcube in such a set, giving a cardinality cut. Lazy cycle cuts."""
import itertools, sys
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical195
m, target = int(sys.argv[1]), int(sys.argv[2])
V = 1 << m
cls = []
for v in range(V):
    nb = [u + 1 for u in (v ^ (1 << d) for d in range(m))]
    for c in itertools.combinations(nb, 3):
        cls.append([-(v + 1)] + [-x for x in c])
enc = CardEnc.atleast(list(range(1, V + 1)), bound=target, top_id=V, encoding=EncType.totalizer)
s = Cadical195(bootstrap_with=cls + enc.clauses)
while True:
    if not s.solve():
        print(m, target, 'UNSAT'); break
    sel = set(v for v in range(V) if s.get_model()[v] > 0)
    seen = set(); cyc = False
    for v in sel:
        if v in seen: continue
        comp = []; st = [v]; seen.add(v)
        while st:
            u = st.pop(); comp.append(u)
            for d in range(m):
                x = u ^ (1 << d)
                if x in sel and x not in seen: seen.add(x); st.append(x)
        edges = sum(1 for u in comp for d in range(m) if (u ^ (1 << d)) in sel) // 2
        if edges >= len(comp):
            cyc = True; s.add_clause([-(u + 1) for u in comp])
    if not cyc:
        print(m, target, 'SAT', sorted(sel)); break
