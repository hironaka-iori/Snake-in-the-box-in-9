#!/usr/bin/env python3
"""List light words (walks in Q_L from 0) of length k up to letter permutation and reversal.
usage: words.py L kmin kmax [--noback]   (--noback: drop words with a letter repeated immediately,
which would give a 1-move ping-pong f->f'->f; kept by default)"""
import sys, itertools
L, kmin, kmax = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
def relabel(w):
    lab = {}; return tuple(lab.setdefault(c, len(lab)) for c in w)
def gen(k):
    # canonical first-appearance sequences
    def rec(pre, used):
        if len(pre) == k: yield tuple(pre); return
        for c in range(min(used + 1, L)):
            yield from rec(pre + [c], max(used, c + 1))
    yield from rec([], 0)
for k in range(kmin, kmax + 1):
    for w in gen(k):
        r = relabel(w[::-1])
        if r < w: continue
        print(''.join(map(str, w)) if w else '-')
