"""Rebuild a free interval of one arm, retaining the middle and the rest of the snake."""
import argparse
import json
import random
from functools import lru_cache

from witness_audit import HERE, PREVIOUS, check_path, masks, read

BITS = [1 << v for v in range(512)]
FULL = (1 << 512)-1
NEAR = [[v ^ (1 << i) for i in range(9)] for v in range(512)]
NB = [sum(BITS[w] for w in neighbours) for neighbours in NEAR]
HOOD = [NB[v] | BITS[v] for v in range(512)]


def data(bridge):
    left, right = 114, 366
    cores = read(PREVIOUS/"connectors.json")["classes"]
    core, = [tuple(r["path"]) for r in cores.values() if len(r["path"]) == 81
             and r["occurrences"][0]["interior"] == [bridge]]
    assert (core[0],core[-1]) == (left,right)
    paths = [read(HERE/"splice-arm.json")["bridges"][str(bridge)]["best"]["path"]]
    if bridge == 48:
        paths += [read(PREVIOUS/"arms-mixed-best.json")["by_start"]["88"]["path"]]
    else:
        paths += [r["path"] for r in map(json.loads,(PREVIOUS/"repair.jsonl").read_bytes().splitlines())
                  if r["status"] == "witness" and r["length"] == 185]
    aligned = set()
    for p in paths:
        check_path(p)
        for ordered in (p, p[::-1]):
            i=ordered.index(left)
            if tuple(ordered[i:i+len(core)]) == core:
                aligned.add(tuple(ordered))
    grouped = {}
    for source, fixed in masks()[bridge].items():
        if source == "patterns192":
            continue
        for a,b in fixed:
            grouped.setdefault((len(a),len(b)),set()).add((a,b))
    @lru_cache(maxsize=8192)
    def hits(l,r):
        return sum((l[-a:] if a else (),r[:b]) in pairs for (a,b),pairs in grouped.items())
    def score(p):
        i = p.index(left)
        return hits(p[max(0,i-56):i],p[i+len(core):i+len(core)+56])
    return core,aligned,score


def reach(tip,allowed):
    distance = [-1]*512
    distance[tip] = 0
    vertices = [tip]
    for v in vertices:
        for w in NEAR[v]:
            if distance[w] < 0 and BITS[w] & allowed:
                distance[w] = distance[v]+1
                vertices.append(w)
    return distance,vertices


def replacements(original, allowed, anchored, budget, extra, rng):
    start,end = original[0],original[-1]
    size = len(original)
    cap = size + extra
    allowed |= BITS[start]
    if anchored:
        allowed |= BITS[end]
    distance,vertices = reach(end if anchored else start,allowed)
    if anchored:
        # In a tree the prescribed endpoints have just one simple joining path.
        if sum((NB[v]&allowed).bit_count() for v in vertices) == 2*(len(vertices)-1):
            return [],0,False
    if len(vertices) < size-2:
        return [],0,False
    path = [start]
    seen = 0
    limit_hit = False
    result = []
    def save():
        proposal=tuple(path)
        if proposal != original:
            result.append(proposal)
    def visit(v,available):
        nonlocal seen,limit_hit
        if seen == budget:
            limit_hit = True
            return
        seen += 1
        n = len(path)
        if anchored and (NB[v] & BITS[end]):
            if BITS[end] & available and size-2 <= n+1 <= cap:
                path.append(end)
                save()
                path.pop()
            return
        opts = []
        if n < cap:
            for w in NEAR[v]:
                if BITS[w] & available and (not anchored or n+distance[w] < cap):
                    opts.append(w)
        if not anchored and n >= size-2 and (n == size or not opts):
            save()
        rng.shuffle(opts)
        for w in opts:
            path.append(w)
            visit(w,available & ~HOOD[v])
            path.pop()
            if limit_hit:
                break
    visit(start,allowed)
    return result,seen,limit_hit


def footprints(path):
    prefix = [0]
    for v in path:
        prefix.append(prefix[-1] | HOOD[v])
    after = [0]*(len(path)+1)
    for i in reversed(range(len(path))):
        after[i] = after[i+1] | HOOD[path[i]]
    return prefix,after


def diversify(pool,width,rng):
    # One group keeps length-neutral variants capable of a later improvement.
    groups = {}
    for p,h in sorted(pool.items()):
        groups.setdefault(min(2,h),[]).append(p)
    chosen = []
    for paths in groups.values():
        rng.shuffle(paths)
        paths.sort(key=len,reverse=True)
        peak = len(paths[0])
        chosen.append(paths[0])
        best = [p for p in paths[1:] if len(p) >= peak-2]
        chosen.extend(best[:max(0,width-2)])
        diverse = [p for p in paths if p not in chosen and len(p) >= peak-6]
        if diverse:
            chosen.append(rng.choice(diverse))
    return chosen


def windows(p,core,rng,count):
    i = p.index(core[0])
    j = i+len(core)-1
    out = (0,len(p)-1)
    terminal = []
    interior = []
    for a,b in [(0,i),(j,len(p)-1)]:
        lens = [*range(2,13),15,19,24,30,36,44,54,68,b-a]
        for width in sorted(set(lens)):
            if width < 2 or width > b-a:
                continue
            for s in range(a,b-width+1):
                t=s+width
                if s == out[0] or t == out[1]:
                    terminal.append((s,t))
                else:
                    interior.append((s,t))
    rng.shuffle(terminal)
    rng.shuffle(interior)
    take=min(count,len(terminal),max(8,count//5))
    return terminal[:take]+interior[:count-take]


def solve(bridge,args):
    core,seeds,hit_count=data(bridge)
    rng=random.Random(args.seed+bridge)
    beam=sorted(seeds)
    pool={p:hit_count(p) for p in beam}
    best={}
    report=dict(generations=[],initial={},best={})
    def record(p,h):
        for key in ["all"] + (["escaped"] if h==0 else []):
            if key in best and len(p)<=len(best[key]):
                continue
            check_path(p)
            i=p.index(core[0])
            assert p[i:i+len(core)]==core
            best[key]=p
            report["best"][key]=dict(edges=len(p)-1,path=list(p),
                                      arm_lengths=[i,len(p)-i-len(core)],excluded_patterns=h)
    for p in beam:record(p,pool[p])
    report["initial"]=dict(report["best"])
    for generation in range(args.generations):
        nwin=visited=limited=found=0
        for p in beam:
            prefix,after=footprints(p)
            for s,t in windows(p,core,rng,args.windows):
                original=p[s:t+1]
                anchored = s>0 and t<len(p)-1
                start_free = s==0
                segment=original[::-1] if start_free else original
                variants,n,cut=replacements(segment,FULL & ~(prefix[s] | after[t+1]),
                                             anchored,args.nodes,args.extra,rng)
                nwin+=1
                visited+=n
                limited+=cut
                found+=len(variants)
                # Limit each interval's contribution before comparing the whole population.
                variants.sort(key=len,reverse=True)
                for replacement in variants[:args.keep]:
                    q=p[:s]+(replacement[::-1] if start_free else replacement)+p[t+1:]
                    if q in pool:
                        continue
                    h=hit_count(q)
                    pool[q]=h
                    record(q,h)
                if len(pool)>4096:
                    pool={q:pool[q] for q in diversify(pool,args.beam*4,rng)}
                    pool.update({q:hit_count(q) for q in best.values()})
        beam=diversify(pool,args.beam,rng)
        pool={p:pool[p] for p in beam}
        row=dict(generation=generation+1,windows=nwin,visited=visited,truncated=limited,
                 alternative_segments=found,selected=len(beam),
                 best={k:len(v)-1 for k,v in best.items()})
        report["generations"].append(row)
        print(bridge,row,flush=True)
        if len(best["all"])>=193:
            break
    return report


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--generations",type=int,default=5)
    parser.add_argument("--beam",type=int,default=5)
    parser.add_argument("--windows",type=int,default=200)
    parser.add_argument("--nodes",type=int,default=220)
    parser.add_argument("--extra",type=int,default=8)
    parser.add_argument("--keep",type=int,default=8)
    parser.add_argument("--seed",type=int,default=296)
    parser.add_argument("--output",default="rebuild-gaps.json")
    args=parser.parse_args()
    out=dict(settings=vars(args),bridges={})
    for bridge in (48,305):
        out["bridges"][str(bridge)]=solve(bridge,args)
        (HERE/args.output).write_text(json.dumps(out,separators=(",",":"))+"\n",encoding="utf8")
