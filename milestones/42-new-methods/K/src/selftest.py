#!/usr/bin/env python3
"""Self tests: identity re-finding and damage recovery on Q7 (a=50) and Q8 (a=98)."""
import sys, random
sys.path.insert(0, __import__('os').path.dirname(__file__))
from kdrive import *
Q7 = [70,71,69,85,81,17,49,53,37,39,38,34,50,18,22,20,4,0,64,96,100,116,118,119,115,99,107,111,109,125,121,120,88,92,94,95,91,27,59,63,62,60,44,40,41,9,13,15,14,10,74]
Q8 = [0,1,3,7,15,13,12,28,30,62,46,38,36,52,116,124,108,109,111,103,119,55,183,167,175,173,172,188,184,56,40,41,43,59,187,155,153,137,136,138,202,194,192,193,209,211,243,227,235,233,249,253,245,229,228,230,238,254,250,122,106,98,96,97,113,49,177,161,160,162,178,50,18,82,80,88,72,73,75,91,95,223,207,205,204,220,212,214,150,134,132,133,149,21,85,69,68,70,78]
assert is_snake(7, Q7) and len(Q7) == 51 and is_snake(8, Q8) and len(Q8) == 99

def free_set(n, fixed, terms):
    F = set(fixed); T = set(terms); out = set()
    for v in range(1 << n):
        if v in F: continue
        if all((v ^ (1 << d)) not in F or (v ^ (1 << d)) in T for d in range(n)): out.add(v)
    return out

def rand_path(n, a, b, allowed, maxlen, rng, tries=2000):
    """random induced path a -> ... -> b (a,b terminals), interior in allowed, edges <= maxlen"""
    for _ in range(tries):
        path = [a]; forb = set()
        while True:
            u = path[-1]
            if b in forb: break
            nb = [u ^ (1 << d) for d in range(n)]
            if b in nb and len(path) >= 2:
                return path[1:]
            if len(path) >= maxlen: break
            cand = [v for v in nb if v in allowed and v not in forb and v != a]
            if not cand: break
            forb |= {u} | set(nb)
            path.append(rng.choice(cand))
        continue
    return None

def damage(n, S, e, s, idxs, rng):
    """replace O-runs idxs of S (all interior) by random shorter O-facet paths, one at a time"""
    S = list(S)
    for k in idxs:
        R = oruns(S, e, s); (i, j) = R[k]
        if i == 0 or j == len(S) - 1: return None
        pieces, fixed = build_pieces(S, [(i, j)])
        a, b, L = pieces[0][1], pieces[0][2], pieces[0][3]
        F = free_set(n, fixed, [a, b])
        F = {v for v in F if ((v >> e) & 1) != s and all((v ^ (1 << d)) not in (a, b) or True for d in range(n))}
        p = rand_path(n, a, b, F, L, rng)
        if p is None: return None
        if p == S[i:j+1]: continue
        S2 = S[:i] + p + S[j+1:]
        if not is_snake(n, S2): continue
        S = S2
    return S
