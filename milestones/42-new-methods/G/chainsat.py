#!/usr/bin/env python3
"""Exact CP-SAT model for single-segment fibre chains in Q_h x Q_m.
Fibre order = Hamiltonian path H of Q_m (positions 0..N-1). Segment P_i is an induced path of Q_h
in fibre H[i]; end(P_i) = start(P_{i+1}); P_i & P_{i+1} = {that point}; P_i & P_j = {} if H[i]~H[j], |i-j|>1.
usage: chainsat.py h m hamfile idx V [timeout] [workers] [maximize]
Prints SAT + Q_{h+m} vertex sequence, UNSAT, or UNKNOWN."""
import sys, time
from ortools.sat.python import cp_model
h, m = int(sys.argv[1]), int(sys.argv[2]); idx = int(sys.argv[4]); V = int(sys.argv[5])
TO = float(sys.argv[6]) if len(sys.argv) > 6 else 600; W = int(sys.argv[7]) if len(sys.argv) > 7 else 4
MAXI = len(sys.argv) > 8 and sys.argv[8] == 'max'
H = [int(t) for t in open(sys.argv[3]).read().splitlines()[idx].split()]
N = len(H); Q = 1 << h
md = cp_model.CpModel()
x = [[md.NewBoolVar(f"x{i}_{u}") for u in range(Q)] for i in range(N)]
arc = [dict() for _ in range(N)]; st = [[None]*Q for _ in range(N)]; en = [[None]*Q for _ in range(N)]
D = Q  # dummy node
for i in range(N):
    arcs = []
    for u in range(Q):
        for k in range(h):
            w = u ^ (1 << k)
            a = md.NewBoolVar(f"a{i}_{u}_{w}"); arc[i][(u, w)] = a; arcs.append((u, w, a))
            md.AddImplication(a, x[i][u]); md.AddImplication(a, x[i][w])
        s = md.NewBoolVar(f"s{i}_{u}"); e = md.NewBoolVar(f"e{i}_{u}"); st[i][u] = s; en[i][u] = e
        arcs.append((D, u, s)); arcs.append((u, D, e)); arcs.append((u, u, x[i][u].Not()))
    md.AddCircuit(arcs)
    md.AddExactlyOne(st[i]); md.AddExactlyOne(en[i])
    for u in range(Q):
        for k in range(h):
            w = u ^ (1 << k)
            if w > u:  # induced: both chosen -> edge used
                md.AddBoolOr([x[i][u].Not(), x[i][w].Not(), arc[i][(u, w)], arc[i][(w, u)]])
for i in range(N - 1):
    for u in range(Q):
        md.Add(en[i][u] == st[i + 1][u])
        md.AddBoolOr([x[i][u].Not(), x[i + 1][u].Not(), en[i][u]])
for i in range(N):
    for j in range(i + 2, N):
        if bin(H[i] ^ H[j]).count('1') == 1:
            for u in range(Q): md.AddBoolOr([x[i][u].Not(), x[j][u].Not()])
tot = sum(x[i][u] for i in range(N) for u in range(Q))
md.Add(tot >= V)
if MAXI: md.Maximize(tot)
# symmetry (Aut(Q_h)): P_0 starts at 0; first move along axis 0; second move along axis 1
md.Add(st[0][0] == 1)
for k in range(1, h): md.Add(arc[0][(0, 1 << k)] == 0)
for k in range(2, h): md.Add(arc[0][(1, 1 ^ (1 << k))] == 0)
sv = cp_model.CpSolver(); sv.parameters.max_time_in_seconds = TO; sv.parameters.num_workers = W
t0 = time.time(); r = sv.Solve(md); dt = time.time() - t0
name = sv.StatusName(r)
if r in (cp_model.OPTIMAL, cp_model.FEASIBLE):
    seq = []
    for i in range(N):
        u = next(u for u in range(Q) if sv.Value(st[i][u]))
        while True:
            seq.append(u | (H[i] << h))
            if sv.Value(en[i][u]): break
            u = next(w for (a, w), l in arc[i].items() if a == u and sv.Value(l))
    print(f"SAT h={h} m={m} ham={idx} V={V} got={len(seq)} t={dt:.1f} status={name} :", ' '.join(map(str, seq)), flush=True)
else:
    print(f"{'UNSAT' if r == cp_model.INFEASIBLE else 'UNKNOWN'} h={h} m={m} ham={idx} V={V} t={dt:.1f}", flush=True)
