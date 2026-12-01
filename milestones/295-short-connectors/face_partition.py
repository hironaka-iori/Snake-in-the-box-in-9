"""Decide exact bridge completions with local induced-forest occupancy bounds."""
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

from tail_partition import HERE, NEAR, ProofVolumes, allowed_and_bound, closure, leaves, parent
from branch import small_cycles

MASK = (1 << 9) - 1
NEAR4 = [sum(1 << (v ^ step) for step in (1, 2, 4, 8)) for v in range(16)]


def positions(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length()-1
        bits ^= bit


@lru_cache(maxsize=65536)
def forest_cap(bits):
    """Largest subset of this 4-face mask inducing a disjoint union of paths."""
    for v in positions(bits):
        adjacent = NEAR4[v] & bits
        if adjacent.bit_count() > 2:
            claw = [v, *list(positions(adjacent))[:3]]
            return max(forest_cap(bits ^ (1 << x)) for x in claw)
    # Maximum degree is two, so each cyclic component loses exactly one vertex.
    left = bits
    cap = bits.bit_count()
    while left:
        todo = left & -left
        cyclic = True
        while todo:
            bit = todo & -todo
            todo ^= bit
            left ^= bit
            adj = NEAR4[bit.bit_length()-1] & bits
            cyclic = cyclic and adj.bit_count() == 2
            todo |= adj & left
        cap -= int(cyclic)
    return cap


@lru_cache(maxsize=4032)
def face_vertices(base, free):
    vertices = [base]
    for i in positions(free):
        vertices += [v ^ (1 << i) for v in vertices]
    return vertices


def partition(optional):
    # Optimise over all recursive coordinate splits down to dimension four.
    split = {}
    @lru_cache(maxsize=None)
    def best(base, free):
        if free.bit_count()==4:
            vs = face_vertices(base,free)
            bits = sum(1 << i for i,v in enumerate(vs) if v in optional)
            return forest_cap(bits)
        cap, bit = min((best(base,free^(1<<i)) + best(base^(1<<i),free^(1<<i)),1<<i)
                       for i in positions(free))
        split[base,free] = bit
        return cap
    cap = best(0,MASK)
    out = []
    def collect(base, free):
        if free.bit_count()==4:
            full = face_vertices(base,free)
            bits = sum(1 << i for i,v in enumerate(full) if v in optional)
            if bits:
                out.append((full,bits,forest_cap(bits)))
        else:
            bit = split[base,free]
            collect(base,free^bit)
            collect(base^bit,free^bit)
    collect(0,MASK)
    return cap,out


def formula(p, possible, faces, target):
    pins=set(p)
    f=closure.cube.G.Formula()
    x={v:f.variable() for v in sorted(possible-pins)}
    ends=[[],[]]
    for v in sorted(possible):
        old=len(NEAR[v]&pins)
        ns=[x[w] for w in sorted(NEAR[v]) if w in x]
        off=[-x[v]] if v in x else []
        for group in combinations(ns,3-old):
            f.clauses.append(off+[-a for a in group])
        if old==2:
            continue
        e=f.variable()
        ends[v.bit_count()%2].append(e)
        if v in x:
            f.clauses.append([-e,x[v]])
        for group in combinations(ns,2-old):
            f.clauses.append([-e]+[-a for a in group])
        if old==1:
            f.clauses.append(off+[e]+ns)
        else:
            f.clauses.append(off+ns)
            for u in ns:
                f.clauses.append(off+[e,-u]+[w for w in ns if w!=u])
    assert target==191
    for side in range(2):
        # A 191-edge path has opposite-colour endpoints and 96 of each colour.
        f.clauses.append(ends[side])
        f.at_most(ends[side],1)
        lits=[a for v,a in x.items() if v.bit_count()%2==side]
        need=96-sum(v.bit_count()%2==side for v in pins)
        f.at_most(lits,need)
        f.at_most([-a for a in lits],len(lits)-need)
    deficit=[]
    for full,bits,cap in faces:
        inds=list(positions(bits))
        lits=[x[full[i]] for i in inds]
        counts=closure.cube.thresholds(f,lits,cap+1)
        if cap<len(lits):
            f.clauses.append([-counts[cap]])
            # If omitting a vertex lowers the face maximum, a saturated face uses it.
            for i,lit in zip(inds,lits):
                cap_without=forest_cap(bits^(1<<i))
                if cap_without<cap:
                    f.clauses.append([-counts[cap_without],lit])
        deficit.extend(-t for t in counts[:cap])
    f.at_most(deficit,len(deficit)-(target+1-len(p)))
    for cycle in small_cycles(9,possible):
        f.clauses.append([-x[v] for v in sorted(cycle) if v in x])
    return f,x


def main():
    depth,seconds=map(int,sys.argv[1:3])
    filters=set(sys.argv[3:])
    donor,a,b=parent()
    core=donor[a:b+1]
    log=HERE/f"face-depth{depth}.jsonl"
    prior={r["id"]:r["status"] for r in map(json.loads,log.read_bytes().splitlines())} if log.exists() else {}
    pack=ProofVolumes(HERE/f"face-depth{depth}-proofs.zip")
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        tools=closure.cube.rebuild.masks.compilers(work)
        for p,stopped in leaves(core,depth):
            ext=p[len(core):]
            key=("stop-" if stopped else "free-")+"-".join(map(str,ext))
            if (filters and key not in filters) or prior.get(key) in ("excluded","witness","capacity"):
                continue
            possible,reach=allowed_and_bound(p,stopped)
            cap,faces=partition(possible-set(p))
            bound=min(reach,len(p)-1+cap)
            job=dict(id=key,path=p,dimension=9,target=191,blocks=[(0,len(p)-1)],extension=ext,
                     stopped=stopped,face_edge_upper=len(p)-1+cap,edge_upper=bound)
            if bound<191:
                row={k:v for k,v in job.items() if k!="path"}
                row["status"]="capacity"
            else:
                def branch_formula(path,pins,dim,target):
                    return formula(path,possible,faces,target)
                with patch.object(closure.degree_model,"formula",branch_formula):
                    row=closure.decision(job,seconds,work,tools,pack)
            if row["status"]=="witness":
                q=row["path"]
                closure.cube.verify(q)
                assert len(q)==192 and set(p)<=set(q) and (not stopped or p[-1] in (q[0],q[-1]))
                assert closure.shape(q) not in closure.records(9)[1]
            with log.open("a",encoding="utf8") as out:
                out.write(json.dumps(row,separators=(",",":"))+"\n")
            print(key,bound,row["status"],flush=True)
            if row["status"]=="witness":
                break

if __name__=="__main__":
    main()
