"""Search for a longer lift after replacing an interior stretch of the projected walk."""
import argparse
from collections import Counter
from itertools import combinations
import json
import random

from fold import HERE, Lift, bridges, closure, latest, prefix_cuts, source_path


def search_gap(q, fixed, lo, hi, mask, dimension, gain, max_nodes, rng, best_length, cuts):
    tree = Lift(mask, dimension)
    positions = {}
    for i,v in enumerate(q):
        if lo < i < hi:
            continue
        previous = positions.get(i-1,0)
        if tree.append(v, previous, i in fixed) is None:
            return 0, True, None
        positions[i] = len(tree.reps)-1
    first, last = positions[lo], positions[hi]
    prefix = [positions[i] for i in range(lo+1)]
    suffix = [positions[i] for i in range(hi,len(q))]
    segment = [first]
    nodes, finished, best = 0, True, None
    width = hi-lo+gain
    end_fibre = tree.quotient[tree.reps[last]]
    def step():
        nonlocal nodes, finished, best, best_length
        if nodes >= max_nodes:
            finished = False
            return
        nodes += 1
        choices = tree.neighbours[tree.reps[segment[-1]]][:]
        rng.shuffle(choices)
        for v in choices:
            diff = v ^ end_fibre
            distance = min(diff.bit_count(),(diff^mask).bit_count())
            if len(segment)+distance > width:
                continue
            final_edges = len(q)-1 - (hi-lo) + len(segment)+1
            if distance == 1 and final_edges > best_length:
                mark = tree.append(v,segment[-1],successor=last)
                if mark is not None:
                    order = prefix+segment[1:]+[len(tree.reps)-1]+suffix
                    banned = []
                    if cuts:
                        a,b = order.index(positions[min(fixed)]), order.index(positions[max(fixed)])
                        for arm, terms in ((order[:a][::-1],cuts["left"]),(order[b+1:],cuts["right"])):
                            banned.extend((arm[:len(t)],t) for t in terms)
                    outcome = tree.lift(order,banned)
                    if outcome:
                        p,c = outcome
                        closure.cube.verify(p)
                        assert len(p)-1 == final_edges and all(p[i if i<=lo else i+final_edges-len(q)+1]==q[i] for i in fixed)
                        best_length = final_edges
                        best = dict(edges=final_edges,path=p,free_components=c)
                    tree.undo(mark)
            if len(segment)+2 > width:
                continue
            mark = tree.append(v,segment[-1])
            if mark is not None:
                segment.append(len(tree.reps)-1)
                step()
                segment.pop()
                tree.undo(mark)
                if not finished:
                    return
    step()
    return nodes,finished,best


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("source")
    ap.add_argument("bridge",type=int)
    ap.add_argument("--widths",default="4,8,12")
    ap.add_argument("--gain",type=int,default=4)
    ap.add_argument("--threshold",type=int,required=True)
    ap.add_argument("--nodes",type=int,default=1600)
    ap.add_argument("--stride",type=int,default=6)
    ap.add_argument("--masks",type=int,default=36)
    ap.add_argument("--output",required=True)
    ap.add_argument("--escape", action="store_true")
    args=ap.parse_args()
    if args.source.startswith("archive-"):
        dimension,q = closure.donors()[args.source.removeprefix("archive-")]
        fixed = set()
    else:
        q,a,b = source_path(args.source,args.bridge)
        fixed = set(range(a,b+1))
        dimension = 9
    conflicts = {(i,j) for j in range(len(q)) for i in range(j)
                 if ((q[i]^q[j]).bit_count()!=1 if j==i+1 else (q[i]^q[j]).bit_count()<2)}
    dest=HERE/args.output
    rows=list(map(json.loads,dest.read_bytes().splitlines())) if dest.exists() else []
    previous = {tuple(r["gap"]):r for r in rows}
    best_length = max([args.threshold-1]+[r["best"]["edges"] for r in rows if r["best"]])
    masks = [(1<<x)|(1<<y) for x,y in combinations(range(dimension),2)]
    rng = random.Random(1296)
    rng.shuffle(masks)
    snapshot = sorted(k for k,r in latest(HERE/"prefix-191.jsonl").items() if r["status"]=="excluded")
    cuts = prefix_cuts(args.bridge,set(snapshot)) if fixed else {}
    with dest.open("a",encoding="utf8") as f:
        for width in map(int,args.widths.split(",")):
            starts = range(0,len(q)-width,args.stride)
            if conflicts:
                starts = sorted({i for pair in conflicts for j in pair if j not in fixed
                                 for i in range(max(0,j-width+1),min(j,len(q)-width))})
            for lo in starts:
                hi=lo+width
                if any(lo<i<hi for i in fixed) or (lo,hi) in previous:
                    continue
                row = dict(source=args.source,bridge=args.bridge,gap=[lo,hi],mask_order=masks[:args.masks],
                           threshold=best_length+1,gain=args.gain,node_limit=args.nodes,require_escape=args.escape,
                           certified_prefixes=snapshot, cases=[], best=None)
                for m in masks[:args.masks]:
                    nodes,finished,best = search_gap(q,fixed,lo,hi,m,dimension,args.gain,args.nodes,
                                                random.Random(1296+lo+hi+m),best_length,cuts if args.escape else {})
                    row["cases"].append([m,nodes,finished])
                    if best:
                        best["mask"] = m
                        vs = set(best["path"])
                        best["escaped"] = all(not set(t)<=vs for terms in cuts.values() for t in terms)
                        assert not args.escape or best["escaped"]
                        row["best"] = best
                        best_length=best["edges"]
                        print(args.source,args.bridge,lo,hi,m,best_length,flush=True)
                    if dimension==9 and best_length>=192: break
                print(json.dumps(row,separators=(",",":")),file=f,flush=True)
                if dimension==9 and best_length>=192:return
            print("width",width,"best at least threshold",best_length if best_length>=args.threshold else None,flush=True)


if __name__=="__main__":
    main()
