#!/usr/bin/env python3
"""Decompose a Q6xQ3 snake (vertex list) into light word + segments in fchain coordinates.
Library: decompose(s) -> (word, segs) where segs = [(fibre, [heavy points])]."""
import collections
def decompose(s):
    t = [(s[k] ^ s[k+1]).bit_length() - 1 for k in range(len(s) - 1)]
    c = collections.Counter(t)
    light = sorted(range(9), key=lambda a: (c.get(a, 0), a))[:3]
    heavy = [a for a in range(9) if a not in light]
    lm = [m for m in t if m in light]
    lab = {}
    for m in lm: lab.setdefault(m, len(lab))
    for m in light: lab.setdefault(m, len(lab))
    word = ''.join(str(lab[m]) for m in lm)
    L = sorted(lab, key=lambda m: lab[m])
    def split(v):
        return (sum(((v >> a) & 1) << j for j, a in enumerate(heavy)),
                sum(((v >> a) & 1) << j for j, a in enumerate(L)))
    f0 = split(s[0])[1]
    segs = []; pf = None
    for v in s:
        u, f = split(v); f ^= f0
        if f != pf: segs.append((f, [])); pf = f
        segs[-1][1].append(u)
    return word, segs
def canon_word(w):
    lab = {}; a = ''.join(str(lab.setdefault(c, len(lab))) for c in w)
    lab = {}; b = ''.join(str(lab.setdefault(c, len(lab))) for c in w[::-1])
    return min(a, b)
