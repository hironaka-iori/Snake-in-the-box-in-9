#!/usr/bin/env python3
"""Screw-periodic snake SAT model.
A snake v_0..v_N in Q_n whose transition sequence satisfies t_{p+m} = pi(t_p), i.e.
v_{im+j} = g^i(v_j) with g(x) = P(x) ^ mask (P a coordinate permutation). v_0 = 0 (WLOG,
translation conjugates mask). Free variables: X[j][v], j = 1..m-1. Induced-path condition:
each vertex used at most once, and an occupied vertex has <= 2 occupied neighbours
(<= 1 at the two ends). Solve with cadical; decode, verify.
Usage: screwsat.py n N perm(comma list, perm[c]=image coord) mask m timeout [outfile]"""
import sys, subprocess, os, itertools, tempfile
from itertools import combinations

def build(n, N, perm, mask, m):
    V = 1 << n
    def P(x):
        y = 0
        for c in range(n):
            if x >> c & 1: y |= 1 << perm[c]
        return y
    g = [P(x) ^ mask for x in range(V)]
    ginv = [0]*V
    for x in range(V): ginv[g[x]] = x
    nv = [0]
    def new():
        nv[0] += 1; return nv[0]
    cls = []
    # domain for layer j
    pc = [bin(x).count("1") for x in range(V)]
    if pc[mask] % 2 != m % 2: return None
    X = {}
    for j in range(1, m):
        for v in range(V):
            if pc[v] % 2 == j % 2 and pc[v] <= j and pc[v ^ mask] <= m - j:
                X[j, v] = new()
    if m == 1:
        pass
    # exactly one per layer
    for j in range(1, m):
        lits = [X[j, v] for v in range(V) if (j, v) in X]
        if not lits: return None
        cls.append(lits)
        amo(lits, cls, new)
    # transitions
    def lit(j, v):  # returns var, True (const), or None (false)
        if j == 0: return True if v == 0 else None
        if j == m: return True if v == mask else None
        return X.get((j, v))
    for j in range(0, m):
        for v in range(V):
            a = lit(j, v)
            if a is None: continue
            nbr = [lit(j+1, v ^ (1 << c)) for c in range(n)]
            if True in nbr: continue
            nb = [b for b in nbr if b is not None]
            if a is True: cls.append(nb)
            else: cls.append([-a] + nb)
    # positions
    occ = [new() for _ in range(V)]
    plist = [[] for _ in range(V)]  # literals placing vertex u at some kept position
    gp = list(range(V))  # g^i
    const_occ = set()
    for p in range(N + 1):
        i, j = divmod(p, m)
        if i > 0 and j == 0:
            pass
        if j == 0:
            # vertex g^i(0)
            x = 0
            for _ in range(i): x = g[x]
            plist[x].append(True)
        else:
            for v in range(V):
                if (j, v) in X:
                    x = v
                    for _ in range(i): x = g[x]
                    plist[x].append(X[j, v])
    for u in range(V):
        consts = sum(1 for l in plist[u] if l is True)
        vs = [l for l in plist[u] if l is not True]
        if consts > 1: return None
        if consts == 1:
            cls.append([occ[u]])
            for l in vs: cls.append([-l])
        else:
            for l in vs: cls.append([-l, occ[u]])
            if len(vs) > 1: amo(vs, cls, new)
    # degree <= 2
    for u in range(V):
        nb = [occ[u ^ (1 << c)] for c in range(n)]
        for a, b, c in combinations(nb, 3):
            cls.append([-occ[u], -a, -b, -c])
    # ends
    nb0 = [occ[1 << c] for c in range(n)]
    for a, b in combinations(nb0, 2): cls.append([-a, -b])
    I, J = divmod(N, m)
    for v in range(V):
        e = lit(J, v)
        if e is None: continue
        x = v
        for _ in range(I): x = g[x]
        nb = [occ[x ^ (1 << c)] for c in range(n)]
        for a, b in combinations(nb, 2):
            cls.append(([] if e is True else [-e]) + [-a, -b])
    return nv[0], cls, X, g

def amo(lits, cls, new):
    if len(lits) <= 6:
        for a, b in combinations(lits, 2): cls.append([-a, -b])
        return
    # sequential counter
    s = [new() for _ in range(len(lits) - 1)]
    cls.append([-lits[0], s[0]])
    for i in range(1, len(lits) - 1):
        cls.append([-lits[i], s[i]]); cls.append([-s[i-1], s[i]]); cls.append([-lits[i], -s[i-1]])
    cls.append([-lits[-1], -s[-1]])

def solve(n, N, perm, mask, m, timeout, tag="x"):
    r = build(n, N, perm, mask, m)
    if r is None: return "TRIVUNSAT", None
    nvars, cls, X, g = r
    fd, fn = tempfile.mkstemp(suffix=".cnf", dir=os.environ.get("TMPD", "/tmp"))
    with os.fdopen(fd, "w") as f:
        f.write(f"p cnf {nvars} {len(cls)}\n")
        f.write("".join(" ".join(map(str, c)) + " 0\n" for c in cls))
    try:
        out = subprocess.run(["cadical", "-q", "-t", str(timeout), fn], capture_output=True, text=True).stdout
    finally:
        os.unlink(fn)
    if "s UNSATISFIABLE" in out: return "UNSAT", None
    if "s SATISFIABLE" not in out: return "UNKNOWN", None
    val = set()
    for line in out.splitlines():
        if line.startswith("v"):
            for t in line.split()[1:]:
                t = int(t)
                if t > 0: val.add(t)
    w = [0]
    for j in range(1, m):
        vs = [v for v in range(1 << n) if (j, v) in X and X[j, v] in val]
        assert len(vs) == 1
        w.append(vs[0])
    seq = []
    for p in range(N + 1):
        i, j = divmod(p, m)
        x = w[j]
        for _ in range(i): x = g[x]
        seq.append(x)
    return "SAT", seq

if __name__ == "__main__":
    n, N = int(sys.argv[1]), int(sys.argv[2])
    perm = [int(t) for t in sys.argv[3].split(",")]
    mask, m, to = int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
    st, seq = solve(n, N, perm, mask, m, to)
    print(st)
    if seq:
        sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../40-lower-bound-search/src"))
        from check import check
        print("check:", check(n, seq) or "OK", "edges", len(seq) - 1)
        print("BEST", len(seq) - 1, ":", " ".join(map(str, seq)))
