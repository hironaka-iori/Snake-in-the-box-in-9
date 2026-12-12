#!/usr/bin/env python3
"""Facet decomposition of a snake along axis e with fixed side s.
fixed side s: vertices with bit e == s are 'native' (kept fixed); the other
facet O holds the 'returns'. See README for definitions."""
import json, sys
def load_bank(path):
    return [d['vertex_sequence'] for d in json.load(open(path))]

def runs(seq, e):
    out = []; cur = [0]
    for i in range(1, len(seq)):
        if ((seq[i] >> e) & 1) == ((seq[i-1] >> e) & 1): cur.append(i)
        else: out.append(cur); cur = [i]
    out.append(cur); return out

def regions(n, seq, e, s, released=()):
    """Return (fixed_idx, terminals, regions). released: indices of native runs freed (not used here)."""
    bit = 1 << e
    nat = set(v for v in seq if ((v >> e) & 1) == s)
    # free O vertices: w in O with w^bit not native
    A = set(w ^ bit for w in range(1 << n) if ((w >> e) & 1) == s and w not in nat)
    rs = runs(seq, e)
    # terminals: shadows of native run ends adjacent to an O-run
    T = []
    for k, r in enumerate(rs):
        if ((seq[r[0]] >> e) & 1) != s: continue
        if r[0] > 0: T.append(seq[r[0]] ^ bit)
        if r[-1] < len(seq) - 1: T.append(seq[r[-1]] ^ bit)
    Tset = set(T)
    # components of A u T in O (terminals do not propagate)
    comp = {}; regs = []
    for t in T:
        if t in comp: continue
        stack = [t]; comp[t] = len(regs); cur = {t}
        while stack:
            x = stack.pop()
            if x in Tset and x != t and False: pass
            for i in range(n):
                if i == e: continue
                y = x ^ (1 << i)
                if (y in A or y in Tset) and y not in comp:
                    comp[y] = len(regs); cur.add(y)
                    if y not in Tset: stack.append(y)
                    else: stack.append(y)
        regs.append(cur)
    return rs, T, regs

if __name__ == "__main__":
    n = 9; bank = load_bank(sys.argv[1])
    for si, seq in enumerate(bank[:int(sys.argv[2]) if len(sys.argv) > 2 else None]):
        for e in range(n):
            for s in (0, 1):
                rs, T, regs = regions(n, seq, e, s)
                nO = sum(1 for v in seq if ((v >> e) & 1) != s)
                sizes = sorted((len(r), sum(1 for t in T if t in r)) for r in regs)
                print(si, e, s, 'runs', len(rs), 'Oused', nO, 'regs', sizes[-4:], 'nreg', len(regs))
