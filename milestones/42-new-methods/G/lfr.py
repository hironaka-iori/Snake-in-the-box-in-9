#!/usr/bin/env python3
"""LF_r(Q_h): max vertices of an induced linear forest in Q_h with at most r components (paths). CP-SAT, routes model."""
import sys
from ortools.sat.python import cp_model
h = int(sys.argv[1]); Q = 1 << h
for r in range(1, int(sys.argv[2]) + 1):
    md = cp_model.CpModel(); x = [md.NewBoolVar(f"x{v}") for v in range(Q)]
    arcs = []; st = []; arc = {}
    for v in range(Q):
        for k in range(h):
            w = v ^ (1 << k); a = md.NewBoolVar(""); arc[(v, w)] = a; arcs.append((v + 1, w + 1, a))
            md.AddImplication(a, x[v]); md.AddImplication(a, x[w])
        s = md.NewBoolVar(""); e = md.NewBoolVar(""); st.append(s)
        arcs += [(0, v + 1, s), (v + 1, 0, e), (v + 1, v + 1, x[v].Not())]
    for v in range(Q):
        for k in range(h):
            w = v ^ (1 << k)
            if w > v: md.AddBoolOr([x[v].Not(), x[w].Not(), arc[(v, w)], arc[(w, v)]])
    md.AddMultipleCircuit(arcs); md.Add(sum(st) <= r); md.Add(x[0] == 1)
    md.Maximize(sum(x))
    sv = cp_model.CpSolver(); sv.parameters.num_workers = 1; sv.parameters.max_time_in_seconds = 1800
    res = sv.Solve(md)
    print(f"LF_{r}(Q{h}) = {int(sv.ObjectiveValue())} status={sv.StatusName(res)} bound={sv.BestObjectiveBound()} t={sv.WallTime():.1f}", flush=True)
