"""Separate an LP solution from the exact weighted inequalities on small vertex sets."""
from itertools import combinations
from pathlib import Path
import argparse
import json
import os
import sys
import tempfile
from time import monotonic

os.environ["OPENBLAS_NUM_THREADS"] = "1"
sys.path.append(str(Path(tempfile.gettempdir()) / "snake297-highs"))
import highspy
import numpy as np

from geometry import HERE, NEAR, candidates, expression, face, geometry
from optimise import new_forest_cuts, rounded_certificate
from verify import row as checked_row


def model():
    lp = highspy.Highs()
    lp.setOptionValue("threads", 1)
    lp.setOptionValue("output_flag", False)
    lp.setOptionValue("solver", "simplex")
    lp.changeObjectiveSense(highspy.ObjSense.kMaximize)
    return lp


def columns(lp, costs):
    n = len(costs)
    lp.addCols(n, costs, np.zeros(n), np.ones(n), 0, np.zeros(n+1,dtype=np.int32), [], [])


def add_rows(lp, rows):
    if not rows:
        return
    starts = [0]
    inds = []
    coeff = []
    for _, ids, weights, _ in rows:
        inds.extend(ids)
        coeff.extend(weights)
        starts.append(len(inds))
    lp.addRows(len(rows), np.full(len(rows),-highspy.kHighsInf), [r[3] for r in rows],
               len(inds), starts, inds, coeff)


def containing_forests(vertices, optional):
    # Each branching obstruction must lose at least one optional vertex. All feasible
    # subsets are contained in a terminal forest, enough for nonnegative objectives.
    pos = {v:i for i,v in enumerate(vertices)}
    adj = [sum(1 << pos[u] for u in NEAR[v] if u in pos) for v in vertices]
    full = (1 << len(vertices))-1
    opt = (1 << len(optional))-1
    stack = [full]
    visited = {full}
    leaves = set()
    while stack:
        mask = stack.pop()
        obstruction = 0
        for i, neighbours in enumerate(adj):
            if mask & (1 << i):
                ns = neighbours & mask
                if ns.bit_count() >= 3:
                    a = ns & -ns
                    ns ^= a
                    b = ns & -ns
                    ns ^= b
                    obstruction = (1 << i) | a | b | (ns & -ns)
                    break
        if not obstruction:
            rem = mask
            while rem:
                comp = todo = rem & -rem
                cyclic = True
                while todo:
                    bit = todo & -todo
                    todo ^= bit
                    ns = adj[bit.bit_length()-1] & mask
                    cyclic &= ns.bit_count() == 2
                    new = ns & ~comp
                    comp |= new
                    todo |= new
                if cyclic:
                    obstruction = comp
                    break
                rem ^= comp
        if not obstruction:
            leaves.add(mask & opt)
            continue
        choices = obstruction & opt
        while choices:
            bit = choices & -choices
            choices ^= bit
            child = mask ^ bit
            if child not in visited:
                visited.add(child)
                stack.append(child)
    assert leaves
    return sorted(leaves)


def separate(base, axes, optional, fixed, values):
    leaves = containing_forests(optional+fixed, optional)
    k = len(optional)
    z = np.array([values[v] for v in optional])
    masks = np.asarray(leaves, dtype=np.int64)
    allowed = ((masks[:,None] >> np.arange(k)) & 1).astype(np.int32)
    lp = model()
    columns(lp, z)
    row, col = np.nonzero(allowed)
    counts = np.bincount(row, minlength=len(leaves))
    starts = np.r_[0,np.cumsum(counts)]
    lp.addRows(len(leaves), np.full(len(leaves),-highspy.kHighsInf), np.ones(len(leaves)),
               len(col), starts, col, np.ones(len(col)))
    lp.run()
    if lp.getObjectiveValue() <= 1.000001:
        return None
    weights = np.maximum(0, np.asarray(lp.getSolution().col_value))
    for den in (1, 6, 60, 2520):
        w = np.rint(weights*den).astype(np.int32)
        cap = int(np.max(allowed @ w))
        margin = float(w @ z)-cap
        if margin > 1e-5:
            coefficients = {v:int(c) for v,c in zip(optional,w) if c}
            spec = ["support",base,axes,sorted(coefficients.items())]
            return spec, coefficients, cap
    return None


def regions(values, sites, pins, limit, size, stage):
    ranked = []
    for dim in (5, 6):
        for axes in combinations(range(9), dim):
            free = sum(1 << j for j in axes)
            for base in range(512):
                if base & free:
                    continue
                vertices = set(face(base,axes))
                active = vertices & sites
                if len(active)<5:
                    continue
                fixed = vertices & pins
                ranking = sorted(active,key=lambda v: -(values[v]+0.06*len(NEAR[v]&(active|fixed))))
                picked = sorted(ranking[:size])
                score = sum(values[v]*(len(NEAR[v] & (set(picked)|fixed))+1) for v in picked)/len(picked)
                ranked.append((score,base,axes,picked,sorted(fixed)))
    ranked.sort(reverse=True)
    # Include dense sets and a changing systematic sample of the remaining faces.
    first = min(len(ranked),limit//2)
    stride = max(1,(len(ranked)-first)//max(1,limit-first))
    return ranked[:first] + ranked[first+(stage%stride)::stride][:limit-first]


def endpoint_rows(values, outside, pins, odd):
    choices = []
    for v in sorted(outside):
        ns = NEAR[v] & outside
        charged = sorted(w for w in ns if values[w] < values[v])
        lower = (2-len(NEAR[v] & pins))*values[v]-sum(min(values[v],values[w]) for w in ns)
        if lower > 1e-7:
            choices.append((v, charged))
    for side in ((-1,0,1) if odd else (-1,)):
        spec = ["endpoints",side,[(v,c) for v,c in choices if side == -1 or v.bit_count()%2 == side]]
        row, cap = expression(spec)
        if sum(values[v]*c for v,c in row.items()) > cap+1e-6:
            yield spec,row,cap


def run(args):
    pins, outside = geometry()
    sites = sorted(outside)
    ix = {v:i for i,v in enumerate(sites)}
    n = len(sites)
    lp = model()
    columns(lp,np.ones(n))
    rows = []
    seen = set()
    def add(spec, row, cap):
        sig = tuple(sorted((ix[v],c) for v,c in row.items() if c))
        if (sig,cap) in seen or sum(max(0,c) for _,c in sig) <= cap:
            return
        seen.add((sig,cap))
        ids,weights = zip(*sig)
        rows.append((spec,ids,weights,cap))
    for spec in candidates(True):
        add(spec,*expression(spec))
    for v in sites:
        spec = ["neighbour",v]
        add(spec,*expression(spec))
    if args.odd:
        for side in (-1,1):
            spec = ["odd-balance",side]
            add(spec,*expression(spec))
    if args.warm:
        for _, spec in json.loads((HERE / args.warm).read_bytes())["multipliers"]:
            if spec[0] == "support":
                add(spec,*checked_row(spec,192,args.odd))
    add_rows(lp,rows)
    started = monotonic()
    best = None
    for stage in range(args.stages+1):
        lp.run()
        solution = lp.getSolution()
        assert lp.getModelStatus() == highspy.HighsModelStatus.kOptimal
        cert = rounded_certificate(range(2*n,2*n+len(rows)), solution.row_dual, [None]*(2*n)+rows,n,True)
        if best is None or cert["optional_numerator"]*best["denominator"] < best["optional_numerator"]*cert["denominator"]:
            best = cert
            best.update(separation_stage=stage, row_count=len(rows), optional_sites=n, middle_vertices=len(pins),
                        odd_edges=args.odd)
            out = HERE / args.output
            pending = out.with_suffix(".pending")
            pending.write_text(json.dumps(best,separators=(",",":"))+"\n",encoding="utf8")
            pending.replace(out)
        print("stage",stage,"constraints",len(rows),"LP edge upper",lp.getObjectiveValue()+80,
              "integer certificate",best["edge_upper"],flush=True)
        if stage == args.stages or monotonic()-started >= args.seconds:
            break
        z = dict(zip(sites, solution.col_value))
        old = len(rows)
        for found in endpoint_rows(z, outside, pins, args.odd):
            add(*found)
        for spec in new_forest_cuts(z, sites):
            add(spec,*expression(spec))
        for _,base,axes,optional,fixed in regions(z,outside,pins,args.regions,args.sites,stage):
            found = separate(base,axes,optional,fixed,z)
            if found:
                add(*found)
            if monotonic()-started >= args.seconds:
                break
        if len(rows) == old:
            break
        add_rows(lp,rows[old:])


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--sites",type=int,default=14)
    ap.add_argument("--regions",type=int,default=240)
    ap.add_argument("--stages",type=int,default=12)
    ap.add_argument("--seconds",type=float,default=42)
    ap.add_argument("--output",default="bound-support.json")
    ap.add_argument("--odd",action="store_true")
    ap.add_argument("--warm")
    run(ap.parse_args())
