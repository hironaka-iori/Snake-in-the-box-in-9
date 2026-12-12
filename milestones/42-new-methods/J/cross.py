#!/usr/bin/env python3
"""Crossover + SAT repair. For a match (A, B, rev, i, j, m, pi) from align.py, map B by
v -> pi(v) ^ x (pi completed in every way on unused coordinates, x so that B'[j] = A[i]),
splice C = A[:i+1] + B'[j+1:] (191 + delta edges; A and B' agree on the stretch, so the
splice point inside it does not matter). Conflicts (equal or adjacent non-consecutive
vertices) exist only between A's part and B's part. Every pair of windows of length <= L
(head/tail windows allowed) whose interiors cover one end of every conflict is a repair
instance; SAT asks for >= 192 edges. Restart-safe log: logs/cross/{shard}.txt.
Usage: cross.py MATCHES.json L TIMEOUT NSHARD SHARD [maxdelta] [mindelta]"""
import sys, os, json, time, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from repair import repair, is_snake
from sweep2 import found, BANK
n = 9
def perm_apply(pi, v):
    r = 0
    for b in range(n):
        if v >> b & 1: r |= 1 << pi[b]
    return r
def conflicts(C, cut):
    pos = {}
    for k, v in enumerate(C):
        pos.setdefault(v, []).append(k)
    out = []
    for y in range(cut + 1, len(C)):
        v = C[y]
        for u in [v] + [v ^ (1 << b) for b in range(n)]:
            for x in pos.get(u, ()):
                if x <= cut and not (x == cut and y == cut + 1 and u != v):
                    out.append((x, y))
    return out
def covering_pairs(N, confl, L, maxpairs):
    # windows (a, a+L) with a in [-1, N-1-L]; interior a+1..a+L-1
    starts = list(range(-1, N - L))
    def cov(a): return set(range(max(0, a + 1), min(N, a + L)))
    covs = {a: cov(a) for a in starts}
    res = []
    # single windows first (as pairs with nothing): use pair with any disjoint window too
    for a in starts:
        ca = covs[a]
        rest = [(x, y) for (x, y) in confl if x not in ca and y not in ca]
        if not rest:
            res.append([(a, a + L)]); continue
        for a2 in starts:
            if a2 < a + L + 1: continue
            c2 = covs[a2]
            if all(x in c2 or y in c2 for (x, y) in rest):
                res.append([(a, a + L), (a2, a2 + L)])
    # prune: keep spread-out subset
    if len(res) > maxpairs:
        step = len(res) / maxpairs
        res = [res[int(k * step)] for k in range(maxpairs)]
    return res
import hashlib
def canon_key(C):
    def w(s):
        t = [(s[k] ^ s[k+1]).bit_length() - 1 for k in range(len(s) - 1)]; m = {}
        return tuple(m.setdefault(c, len(m)) for c in t)
    return hashlib.md5(repr(min(w(C), w(C[::-1]))).encode()).hexdigest()[:16]
def main():
    mfile, L, T, NS, SH = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
    maxdelta = int(sys.argv[6]) if len(sys.argv) > 6 else 10**9
    mindelta = int(sys.argv[7]) if len(sys.argv) > 7 else 1
    M = json.load(open(mfile))
    M = [x for x in M if mindelta <= x['delta'] <= maxdelta]
    M.sort(key=lambda x: (x['delta'], -x['m']))
    d = os.path.join(HERE, 'logs', 'cross'); os.makedirs(d, exist_ok=True)
    fn = os.path.join(d, f'{os.path.basename(mfile)}_L{L}_{SH}of{NS}.txt')
    done = set(); seenC = set()
    if os.path.exists(fn):
        for line in open(fn):
            done.add(line.split(' |')[0])
            if ' h=' in line: seenC.add(line.split(' h=')[1].split()[0])
    f = open(fn, 'a')
    for idx, x in enumerate(M):
        if idx % NS != SH: continue
        A = BANK[x['A']]['vertex_sequence']; B = BANK[x['B']]['vertex_sequence']
        if x['rev']: B = B[::-1]
        i, j, m = x['i'], x['j'], x['m']
        pi0 = {int(b): a for b, a in x['pi'].items()}
        freeb = [b for b in range(n) if b not in pi0]; freea = [a for a in range(n) if a not in pi0.values()]
        comps = list(itertools.permutations(freea))[:24]
        for ci, perm in enumerate(comps):
            tag = f"{x['A']} {x['B']} {x['rev']} {i} {j} {m} {ci}"
            if tag in done: continue
            pi = dict(pi0); pi.update(zip(freeb, perm))
            xx = A[i] ^ perm_apply(pi, B[j])
            Bp = [perm_apply(pi, v) ^ xx for v in B]
            assert Bp[j:j+m+1] == A[i:i+m+1]
            C = A[:i + 1] + Bp[j + 1:]
            N = len(C)
            h = canon_key(C)
            if h in seenC:
                f.write(f'{tag} | DUP h={h}\n'); continue
            seenC.add(h)
            confl = conflicts(C, i)
            t = time.time()
            if not confl:
                st = 'DIRECT'
                if is_snake(n, C) and N - 1 >= 192: found(x['A'], 'direct', C, 'cross direct')
                f.write(f'{tag} | {N-1} 0 DIRECT h={h}\n'); f.flush(); continue
            pairs = covering_pairs(N, confl, L, 60)
            stats = {}
            for w in pairs:
                st, p = repair(n, C, w, 192, time_budget=T)
                stats[st] = stats.get(st, 0) + 1
                if st == 'SAT':
                    assert is_snake(n, p)
                    found(x['A'], w, p, f'cross {tag}')
                    break
            f.write(f'{tag} | {N-1} {len(confl)} {len(pairs)} {stats} {time.time()-t:.1f} h={h}\n'); f.flush()
main()
