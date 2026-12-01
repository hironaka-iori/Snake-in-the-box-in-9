"""Find a fractional bound; only the subsequently checked integer combination is evidence."""
import argparse
from itertools import combinations
import json
import os
from time import monotonic

for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[name] = "1"
import numpy as np

from geometry import HERE, NEAR, candidates, expression, geometry


def new_forest_cuts(values, sites):
    # Positive terms maximise the edge lower bound at the current relaxed solution.
    outside = set(sites)
    for limit in (1.00001, 1.05, 1.15):
        adj = {v: {w for w in NEAR[v] & outside if values[v]+values[w] > limit} for v in sites}
        todo = {v for v in sites if adj[v]}
        while todo:
            root = min(todo)
            component = [root]
            todo.remove(root)
            for v in component:
                added = adj[v] & todo
                component.extend(sorted(added))
                todo -= added
            edges = [[v, w] for v in sorted(component) for w in sorted(adj[v]) if v < w]
            for anchor in (-1, max(component, key=values.get)):
                spec = ["forest", edges, anchor]
                row, b = expression(spec)
                if sum(values[v]*c for v, c in row.items()) > b+1e-5:
                    yield spec


def rounded_certificate(basis, weight, rows, n, include_threshold):
    best = None
    for den in (120, 2520, 360360, 1048576):
        coverage = [0]*n
        cost = 0
        multipliers = []
        for j, coeff in zip(basis, weight):
            if j < 2*n:
                continue
            t = max(0, round(float(coeff)*den))
            if not t:
                continue
            spec, indices, values, rhs = rows[j]
            cost += t*rhs
            for i, a in zip(indices, values):
                coverage[i] += t*a
            multipliers.append([t,spec])
        cost += sum(max(0, den-v) for v in coverage)
        if best is None or cost*best["denominator"] < best["optional_numerator"]*den:
            best = dict(denominator=den, optional_numerator=cost,
                        edge_upper=80+cost//den, multipliers=multipliers,
                        threshold=192 if include_threshold else None)
    return best


def run(args):
    pins, outside = geometry()
    sites = sorted(outside)
    index = {v: i for i, v in enumerate(sites)}
    n = len(sites)
    rows = [[None, [i], [sign], int(sign == 1)] for sign in (1, -1) for i in range(n)]
    signatures = set()
    def add(spec):
        row, b = expression(spec)
        assert b >= 0
        signature = tuple(sorted((index[v], c) for v, c in row.items() if c))
        if (signature,b) in signatures or sum(max(0,c) for _,c in signature) <= b:
            return
        signatures.add((signature,b))
        indices, values = zip(*signature)
        rows.append([spec,indices,values,b])
    for spec in candidates(args.threshold):
        add(spec)
    matrix = None
    basis = np.arange(n)
    inverse = np.eye(n)
    weights = np.ones(n)
    started = monotonic()
    best = None
    stages = 0
    for iteration in range(args.pivots+1):
        if matrix is None or len(matrix) != len(rows):
            matrix = np.zeros((len(rows),n))
            for j, (_, inds, coefficients, _) in enumerate(rows):
                matrix[j,list(inds)] = coefficients
            rhs = np.array([r[3] for r in rows], dtype=float)
        if iteration % 25 == 0:
            cert = rounded_certificate(basis, weights, rows, n, args.threshold)
            if best is None or cert["optional_numerator"]*best["denominator"] < best["optional_numerator"]*cert["denominator"]:
                best = cert
            if iteration == args.pivots or monotonic()-started > args.seconds:
                break
        if iteration and iteration % 240 == 0:
            inverse = np.linalg.inv(matrix[basis].T)
            weights = inverse.sum(axis=1)
        if weights.min() < -1e-6:
            break
        price = rhs[basis] @ inverse
        reduced = rhs-matrix @ price
        reduced[basis] = 0
        enter = int(np.argmin(reduced))
        if reduced[enter] >= -1e-8:
            cert = rounded_certificate(basis, weights, rows, n, args.threshold)
            if cert["optional_numerator"]*best["denominator"] < best["optional_numerator"]*cert["denominator"]:
                best = cert
            count = len(rows)
            if stages < args.stages:
                for spec in new_forest_cuts(dict(zip(sites, price)), sites):
                    add(spec)
                stages += 1
            if len(rows) == count:
                break
            continue
        inds, coefficients = rows[enter][1:3]
        column = inverse[:,list(inds)] @ np.asarray(coefficients, dtype=float)
        pos = np.flatnonzero(column > 1e-8)
        if not len(pos):
            break
        ratios = np.maximum(weights[pos], 0) / column[pos]
        best_ratio = np.min(ratios)
        ties = pos[ratios <= best_ratio+1e-10]
        # Lexicographic ratios resolve degeneracy among equal-length steps.
        for k in range(n):
            if len(ties) == 1:
                break
            ratios = inverse[ties,k]/column[ties]
            ties = ties[ratios <= min(ratios)+1e-11]
        leave = int(ties[0])
        step = weights[leave]/column[leave]
        row = inverse[leave].copy()/column[leave]
        inverse -= column[:,None]*row
        inverse[leave] = row
        weights -= column*step
        weights[leave] = step
        basis[leave] = enter
    best.update(pivots_attempted=iteration, row_count=len(rows), separation_stages=stages,
                optional_sites=n, middle_vertices=len(pins))
    out = HERE / args.output
    pending = out.with_suffix(".pending")
    pending.write_text(json.dumps(best,separators=(",",":"))+"\n", encoding="utf8")
    pending.replace(out)
    print({k:v for k,v in best.items() if k != "multipliers"}, "nonzero",len(best["multipliers"]),flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--seconds", type=float, default=40)
    parser.add_argument("--pivots", type=int, default=2000)
    parser.add_argument("--stages", type=int, default=8)
    parser.add_argument("--threshold", action="store_true")
    parser.add_argument("--output", default="bound.json")
    run(parser.parse_args())
