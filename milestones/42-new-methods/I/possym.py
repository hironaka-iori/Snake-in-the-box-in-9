#!/usr/bin/env python3
"""Positional (transition-sequence) SAT encoding of reversal-symmetric snakes.

Class (k, w): g(x) = pi(x) ^ c, pi = (0 1)(2 3)...(2k-2 2k-1), c = e_{2k} if w = 1 else 0.
w = 0: N = 2h edges, middle vertex v_0 = 0 fixed by g; path = g(v_h..v_1), v_0, v_1..v_h.
w = 1: N = 2h+1 edges, middle edge {0, g(0) = e_{2k}}; path = g(v_h..v_0), v_0..v_h.
Variables: t[i][d] (transition i: v_i -> v_{i+1}), x[i][d] coordinates (x[0] = 0).
Constraints on every pair of path vertices: half-half (v_i, v_j) and cross (v_i, g v_j);
non-adjacent pairs at Hamming distance >= 2 (parity-aware).
Symmetry breaking by the centralizer of g (fixing v_0): pairs first-touched in order, lower
coordinate of a pair first, fixed coordinates (excluding 2k when w = 1) first-touched in order.
"""
import itertools


class Enc:
    def __init__(self, n, k, w, N):
        assert (N - w) % 2 == 0
        self.n, self.k, self.w, self.N = n, k, w, N
        self.h = (N - w) // 2
        self.pi = list(range(n))
        for p in range(k):
            self.pi[2 * p], self.pi[2 * p + 1] = 2 * p + 1, 2 * p
        self.c = [0] * n
        if w:
            self.c[2 * k] = 1
        self.nv = 0
        self.cls = []
        self.build()

    def new(self):
        self.nv += 1
        return self.nv

    def xor(self, a, b, neg=False):
        """var z = a xor b (xor 1 if neg); a, b literals or Python bools/0/1."""
        # constant handling
        if isinstance(a, bool) or a in (0,) and not isinstance(a, bool):
            pass
        return self._xor(a, b, neg)

    def _xor(self, a, b, neg):
        # a, b: int literals (nonzero) or None meaning constant 0
        if a is None and b is None:
            return 'T' if neg else None
        if a is None:
            return -b if neg else b
        if b is None:
            return -a if neg else a
        z = self.new()
        if neg:
            z0 = -z
        else:
            z0 = z
        # z0 <-> a xor b
        C = self.cls
        C += [[-z0, a, b], [-z0, -a, -b], [z0, -a, b], [z0, a, -b]]
        return z

    def build(self):
        n, h, C = self.n, self.h, self.cls
        self.t = [[self.new() for d in range(n)] for i in range(h)]
        for i in range(h):
            C.append(self.t[i][:])
            for a, b in itertools.combinations(range(n), 2):
                C.append([-self.t[i][a], -self.t[i][b]])
        # local window constraints (implied, help propagation)
        for i in range(h - 1):
            for d in range(n):
                C.append([-self.t[i][d], -self.t[i + 1][d]])
        for i in range(h - 2):
            for d in range(n):
                C.append([-self.t[i][d], -self.t[i + 2][d]])
        # coordinates
        self.x = [[None] * n]
        self.x.append(self.t[0][:])
        for i in range(1, h):
            self.x.append([self._xor(self.x[i][d], self.t[i][d], False) for d in range(n)])
        # pairs
        for i in range(h + 1):
            for j in range(i + 2, h + 1):
                diff = [self._xor(self.x[i][d], self.x[j][d], False) for d in range(n)]
                self.far(diff, j - i)
        for i in range(h + 1):
            for j in range(i, h + 1):
                dist = i + j + self.w
                if self.w == 0 and (i == 0 or j == 0):
                    continue  # v_0 is shared; covered by half-half pairs
                if dist < 2:
                    continue
                diff = [self._xor(self.x[i][d], self.x[j][self.pi[d]], bool(self.c[d])) for d in range(n)]
                self.far(diff, dist)
        self.symbreak()

    def far(self, diff, dist):
        """Hamming(diff) >= 2 given path distance dist >= 2."""
        C = self.cls
        lits = []
        for v in diff:
            if v == 'T':
                lits.append(True)
            elif v is not None:
                lits.append(v)
        nT = sum(1 for v in lits if v is True)
        L = [v for v in lits if v is not True]
        if nT >= 2:
            return
        if nT == 1:
            if dist % 2 == 1:
                C.append(L[:])  # need another diff
            else:
                pass  # hamming even and >=1 -> fine automatically? keep explicit
                C.append(L[:])
            return
        C.append(L[:])
        if dist % 2 == 1:
            for a in L:
                C.append([-a] + [b for b in L if b != a])

    def symbreak(self):
        n, h, k, w, C = self.n, self.h, self.k, self.w, self.cls
        # seen[d][i]: d among t_0..t_{i-1}
        self.seen = [[None] * (h + 1) for d in range(n)]
        for d in range(n):
            prev = None
            for i in range(1, h + 1):
                s = self.new()
                self.seen[d][i] = s
                C.append([-s, self.t[i - 1][d]] + ([prev] if prev else []))
                C.append([s, -self.t[i - 1][d]])
                if prev:
                    C.append([s, -prev])
                prev = s
        chains = []
        # pair order: 2p+1 after 2p; 2p+2 after 2p
        for p in range(k):
            chains.append((2 * p, 2 * p + 1))
            if p + 1 < k:
                chains.append((2 * p, 2 * p + 2))
        fixed = [d for d in range(2 * k, n) if not (w and d == 2 * k)]
        for a, b in zip(fixed, fixed[1:]):
            chains.append((a, b))
        for a, b in chains:
            C.append([-self.t[0][b]])
            for i in range(1, h):
                C.append([-self.t[i][b], self.seen[a][i]])

    def decode(self, model):
        ms = set(l for l in model if l > 0)
        ts = []
        for i in range(self.h):
            ds = [d for d in range(self.n) if self.t[i][d] in ms]
            assert len(ds) == 1
            ts.append(ds[0])
        half = [0]
        for d in ts:
            half.append(half[-1] ^ (1 << d))
        cint = sum(self.c[d] << d for d in range(self.n))

        def g(v):
            y = 0
            for d in range(self.n):
                if v >> d & 1:
                    y |= 1 << self.pi[d]
            return y ^ cint
        if self.w == 0:
            seq = [g(v) for v in reversed(half[1:])] + half
        else:
            seq = [g(v) for v in reversed(half)] + half
        return seq


def is_snake(seq):
    if len(set(seq)) != len(seq):
        return False
    for i in range(len(seq)):
        for j in range(i + 1, len(seq)):
            adj = bin(seq[i] ^ seq[j]).count('1') == 1
            if adj != (j == i + 1):
                return False
    return True
