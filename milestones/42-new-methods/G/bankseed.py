#!/usr/bin/env python3
"""usage: bankseed.py idx k -> prints 'WORD FIXSTRING' for chainw (first k segments of bank snake idx fixed)."""
import sys, collections
from bankdec import B
idx, k = int(sys.argv[1]), int(sys.argv[2]); s = B[idx]
t = [(s[i] ^ s[i+1]).bit_length() - 1 for i in range(len(s) - 1)]
c = collections.Counter(t); order = sorted(range(9), key=lambda i: (c.get(i, 0), i))
light, heavy = order[:4], sorted(order[4:])
lab = {}
for x in t:
    if x in light: lab.setdefault(x, len(lab))
for x in light: lab.setdefault(x, len(lab))
fib = lambda v: sum(((v >> a) & 1) << lab[a] for a in light)
hv = lambda v: sum(((v >> a) & 1) << i for i, a in enumerate(heavy))
f0 = fib(s[0]); segs = []; cur = None
for v in s:
    f = fib(v) ^ f0
    if f != cur: segs.append((f, [])); cur = f
    segs[-1][1].append(hv(v))
word = ''.join(str((segs[i][0] ^ segs[i+1][0]).bit_length() - 1) for i in range(len(segs) - 1))
fx = str(segs[0][1][0]) + ''.join(f",{sum(1 << u for u in P)}:{P[-1]}" for f, P in segs[:k])
print(word, fx)
