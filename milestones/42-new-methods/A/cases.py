#!/usr/bin/env python3
"""Enumerate screw maps g(x)=P(x)^mask of Q_n up to conjugacy fixing 0
(cycle type of P; per-cycle mask pattern up to rotation; equal cycles permuted).
Prints: K perm mask cycletype patterns"""
import sys
from itertools import combinations_with_replacement
def partitions(n, mx=None):
    if mx is None: mx = n
    if n == 0: yield []; return
    for k in range(min(n, mx), 0, -1):
        for r in partitions(n - k, k): yield [k] + r
def necklaces(c):
    seen = set(); out = []
    for b in range(1 << c):
        rots = [((b << r) | (b >> (c - r))) & ((1 << c) - 1) for r in range(c)]
        rep = min(rots)
        if rep not in seen: seen.add(rep); out.append(rep)
    return out
def order(n, perm, mask):
    def g(x):
        y = 0
        for c in range(n):
            if x >> c & 1: y |= 1 << perm[c]
        return y ^ mask
    pts = [0] + [1 << c for c in range(n)]
    cur = pts[:]
    K = 0
    while True:
        cur = [g(x) for x in cur]; K += 1
        if cur == pts: return K
def cases(n):
    for part in partitions(n):
        lens = sorted(set(part), reverse=True)
        choices = []
        for c in lens:
            r = part.count(c)
            choices.append(list(combinations_with_replacement(necklaces(c), r)))
        def rec(i):
            if i == len(lens): yield []; return
            for ch in choices[i]:
                for rest in rec(i + 1): yield [(lens[i], ch)] + rest
        for sel in rec(0):
            perm = [0] * n; mask = 0; base = 0; pats = []
            for c, pl in sel:
                for pat in pl:
                    for k in range(c): perm[base + k] = base + (k + 1) % c
                    mask |= pat << base; base += c; pats.append((c, pat))
            if mask == 0: continue
            yield order(n, perm, mask), perm, mask, part, pats
if __name__ == "__main__":
    n = int(sys.argv[1])
    from collections import Counter
    cs = list(cases(n)); print(len(cs), Counter(c[0] for c in cs))
