#!/usr/bin/env python3
"""Check that every Q5xQ4 bank snake is admitted by the segment model used in chainw.c:
segments induced paths in Q5; pairwise rules (same fibre: non-adjacent+disjoint; adjacent fibres:
consecutive share exactly end=start, otherwise disjoint)."""
import json, os, collections
from bankdec import B
def comp(x, axes): return sum(((x >> a) & 1) << i for i, a in enumerate(axes))
bad = 0; n = 0
for idx, s in enumerate(B):
    t = [(s[i] ^ s[i+1]).bit_length() - 1 for i in range(len(s) - 1)]
    c = collections.Counter(t); order = sorted(range(9), key=lambda i: (c.get(i, 0), i))
    light, heavy = order[:4], sorted(order[4:])
    if sum(c.get(a, 0) for a in light) > 30: continue
    n += 1
    segs = []; cur = None
    for v in s:
        f, u = comp(v, light), comp(v, heavy)
        if f != cur: segs.append((f, [])); cur = f
        segs[-1][1].append(u)
    ok = True
    for f, P in segs:
        for i in range(len(P)):
            for j in range(i+1, len(P)):
                if (bin(P[i]^P[j]).count('1') == 1) != (j == i+1): ok = False
    for i in range(len(segs)):
        for j in range(i+1, len(segs)):
            fi, Pi = segs[i]; fj, Pj = segs[j]; d = bin(fi ^ fj).count('1')
            A, Bs = set(Pi), set(Pj)
            if d == 0:
                if any(bin(a ^ b).count('1') <= 1 for a in A for b in Bs): ok = False
            elif d == 1:
                if j == i + 1:
                    if not (Pi[-1] == Pj[0] and A & Bs == {Pi[-1]}): ok = False
                elif A & Bs: ok = False
    if not ok: bad += 1; print("NOT ADMITTED", idx)
print(f"checked {n} Q5xQ4 bank snakes, not admitted: {bad}")
