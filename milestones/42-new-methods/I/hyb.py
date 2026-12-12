#!/usr/bin/env python3
"""Hybrid positional + vertex-occupancy encoding of reversal-symmetric snakes (class (k, w)).

Half path v_0 = 0, v_1, ..., v_h. w = 0: path = g(v_h..v_1), v_0..v_h (N = 2h edges).
w = 1: path = g(v_h..v_0), v_0..v_h (N = 2h + 1 edges), middle edge {0, g(0) = e_{2k}}.
Variables: t[i][d] transitions (one-hot), x[i][d] coordinates, y[i][v] <-> (v_i = v)
(only for |v| = i mod 2, |v| <= i), H[v] = v in half, P[v] = v in path = H[v] or H[g v].
Correctness: each v at most one position; H[v] and H[g v] not both (v != 0 for w = 0);
every path vertex has <= 2 path neighbours, endpoints v_h has <= 1; for w = 0, v_0's neighbours
are v_1 and g(v_1) only (degree <= 2 covers it). These make the path induced (see README).
Redundant: no coordinate square has 4 path vertices; local window t_i != t_{i+1}, t_{i+2}.
Symmetry breaking by the centralizer of g as in possym.py.
"""
import itertools


class Hyb:
    def __init__(self, n, k, w, N, q4=False):
        assert (N - w) % 2 == 0
        self.n, self.k, self.w, self.N = n, k, w, N
        self.h = (N - w) // 2
        self.pi = list(range(n))
        for p in range(k):
            self.pi[2 * p], self.pi[2 * p + 1] = 2 * p + 1, 2 * p
        self.cint = (1 << (2 * k)) if w else 0
        self.nv = 0
        self.cls = []
        self.q4 = q4
        self.build()

    def g(self, v):
        y = 0
        for d in range(self.n):
            if v >> d & 1:
                y |= 1 << self.pi[d]
        return y ^ self.cint

    def new(self):
        self.nv += 1
        return self.nv

    def build(self):
        n, h, C = self.n, self.h, self.cls
        V = 1 << n
        t = self.t = [[self.new() for d in range(n)] for i in range(h)]
        for i in range(h):
            C.append(t[i][:])
            for a, b in itertools.combinations(range(n), 2):
                C.append([-t[i][a], -t[i][b]])
        for i in range(h - 1):
            for d in range(n):
                C.append([-t[i][d], -t[i + 1][d]])
        for i in range(h - 2):
            for d in range(n):
                C.append([-t[i][d], -t[i + 2][d]])
        # coordinates: x[0] = 0 (None), x[i+1] = x[i] xor t[i]
        x = self.x = [[None] * n]
        for i in range(h):
            row = []
            for d in range(n):
                a, b = x[i][d], t[i][d]
                if a is None:
                    row.append(b)
                else:
                    z = self.new()
                    C += [[-z, a, b], [-z, -a, -b], [z, -a, b], [z, a, -b]]
                    row.append(z)
            x.append(row)
        # y[i][v]
        pc = [bin(v).count('1') for v in range(V)]
        y = self.y = [dict() for i in range(h + 1)]
        y[0][0] = None  # constant true
        for i in range(1, h + 1):
            for v in range(V):
                if pc[v] % 2 == i % 2 and pc[v] <= i:
                    yv = self.new()
                    y[i][v] = yv
                    lits = []
                    for d in range(n):
                        l = x[i][d] if v >> d & 1 else -x[i][d]
                        C.append([-yv, l])
                        lits.append(-l)
                    C.append(lits + [yv])
            # parity/weight restriction is implied, but force x weight via y: at least one y true
            C.append(list(y[i].values()))
        # H[v]
        H = self.H = {}
        for v in range(V):
            occ = [i for i in range(h + 1) if v in y[i]]
            if v == 0:
                H[v] = 'T'
                for i in occ:
                    if i > 0:
                        C.append([-y[i][v]])
                continue
            if not occ:
                H[v] = None
                continue
            hv = self.new()
            H[v] = hv
            C.append([-hv] + [y[i][v] for i in occ])
            for i in occ:
                C.append([hv, -y[i][v]])
            # at most one position: sequential counter
            lits = [y[i][v] for i in occ]
            if len(lits) > 1:
                s_prev = None
                for j, l in enumerate(lits):
                    if j == len(lits) - 1:
                        if s_prev:
                            C.append([-l, -s_prev])
                        break
                    s = self.new()
                    C.append([-l, s])
                    if s_prev:
                        C.append([-s_prev, s])
                        C.append([-l, -s_prev])
                    s_prev = s
        # P[v]
        P = self.P = {}
        for v in range(V):
            a, b = H[v], H[self.g(v)]
            if a == 'T' or b == 'T':
                P[v] = 'T'
                if self.w == 0 and v == 0:
                    continue
                # w = 1: v = 0 or v = g(0); the other one must not be in H (except 0 itself)
                other = b if a == 'T' else a
                if other not in (None, 'T'):
                    C.append([-other])
                continue
            if a is None and b is None:
                P[v] = None
                continue
            if a is None or b is None:
                P[v] = a if b is None else b
                continue
            p = self.new()
            P[v] = p
            C += [[-p, a, b], [p, -a], [p, -b], [-a, -b]]
        # degree constraints
        for v in range(V):
            pv = P[v]
            if pv is None:
                continue
            nb = [P[v ^ (1 << d)] for d in range(n)]
            nT = sum(1 for q in nb if q == 'T')
            L = [q for q in nb if q not in (None, 'T')]
            cap = 2 - nT
            pre = [] if pv == 'T' else [-pv]
            if cap < 0:
                C.append(pre)
                continue
            for comb in itertools.combinations(L, cap + 1):
                C.append(pre + [-q for q in comb])
        # endpoint v_h: its half-neighbours other than v_{h-1}: <= 1 path neighbour in total
        for v, yv in y[h].items():
            nb = [P[v ^ (1 << d)] for d in range(n)]
            L = [q for q in nb if q not in (None, 'T')]
            nT = sum(1 for q in nb if q == 'T')
            if nT >= 2:
                C.append([-yv])
                continue
            if nT == 1:
                for q in L:
                    C.append([-yv, -q])
            else:
                for a, b in itertools.combinations(L, 2):
                    C.append([-yv, -a, -b])
        # squares
        for d1, d2 in itertools.combinations(range(n), 2):
            m = (1 << d1) | (1 << d2)
            for base in range(V):
                if base & m:
                    continue
                sq = [P[base], P[base ^ (1 << d1)], P[base ^ (1 << d2)], P[base ^ m]]
                if any(q is None for q in sq):
                    continue
                L = [-q for q in sq if q != 'T']
                C.append(L)
        if self.w == 1:
            f = 1 << (2 * self.k)
            for v in range(V):
                if v not in (0, f) and self.g(v) == v ^ f and H[v] not in (None, 'T'):
                    C.append([-H[v]])
        if self.q4:
            self.add_q4()
        self.symbreak()

    def add_q4(self):
        # at most 8 path vertices in each Q4 (sequential counter, simple)
        from pysat.card import CardEnc, EncType
        n, V, C = self.n, 1 << self.n, self.cls
        for dims in itertools.combinations(range(n), 4):
            mask = sum(1 << d for d in dims)
            sub = [sum(((s >> j) & 1) << d for j, d in enumerate(dims)) for s in range(16)]
            for base in range(V):
                if base & mask:
                    continue
                qs = [self.P[base | s] for s in sub]
                nT = sum(1 for q in qs if q == 'T')
                L = [q for q in qs if q not in (None, 'T')]
                if len(L) + nT <= 8:
                    continue
                enc = CardEnc.atmost(lits=L, bound=8 - nT, top_id=self.nv, encoding=EncType.seqcounter)
                self.nv = max(self.nv, enc.nv)
                C += enc.clauses

    def symbreak(self):
        n, h, k, w, C, t = self.n, self.h, self.k, self.w, self.cls, self.t
        seen = [[None] * (h + 1) for d in range(n)]
        for d in range(n):
            prev = None
            for i in range(1, h + 1):
                s = self.new()
                seen[d][i] = s
                C.append([-s, t[i - 1][d]] + ([prev] if prev else []))
                C.append([s, -t[i - 1][d]])
                if prev:
                    C.append([s, -prev])
                prev = s
        chains = []
        for p in range(k):
            chains.append((2 * p, 2 * p + 1))
            if p + 1 < k:
                chains.append((2 * p, 2 * p + 2))
        fixed = [d for d in range(2 * k, n) if not (w and d == 2 * k)]
        for a, b in zip(fixed, fixed[1:]):
            chains.append((a, b))
        for a, b in chains:
            C.append([-t[0][b]])
            for i in range(1, h):
                C.append([-t[i][b], seen[a][i]])

    def decode(self, model):
        ms = set(l for l in model if l > 0)
        half = [0]
        for i in range(self.h):
            ds = [d for d in range(self.n) if self.t[i][d] in ms]
            assert len(ds) == 1
            half.append(half[-1] ^ (1 << ds[0]))
        if self.w == 0:
            return [self.g(v) for v in reversed(half[1:])] + half
        return [self.g(v) for v in reversed(half)] + half

    def prefix_assumptions(self, prefix):
        return [self.t[i][d] for i, d in enumerate(prefix)]


def is_snake(seq):
    if len(set(seq)) != len(seq):
        return False
    for i in range(len(seq)):
        for j in range(i + 1, len(seq)):
            adj = bin(seq[i] ^ seq[j]).count('1') == 1
            if adj != (j == i + 1):
                return False
    return True
