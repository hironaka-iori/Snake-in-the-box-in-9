"""Partition all completions of the exceptional bridge by an initial segment of one tail."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"294-wider-free-block"))
from bridge import parent, closure, ProofVolumes

NEAR = tuple(frozenset(v ^ (1 << i) for i in range(9)) for v in range(512))


def leaves(core, depth):
    def grow(path, more):
        yield path, bool(more)
        if more:
            pins = set(path)
            tip = path[-1]
            for v in sorted(NEAR[tip]-pins):
                if NEAR[v] & pins == {tip}:
                    yield from grow(path+[v],more-1)
    return grow(core,depth)


def allowed_and_bound(path, stopped):
    pins = set(path)
    tips = {path[0]} if stopped else {path[0],path[-1]}
    # An optional vertex with two neighbours on a contiguous middle would
    # close a cycle. Any single attachment must use an extendible endpoint.
    optional = set()
    for v in range(512):
        if v not in pins:
            adjacent = NEAR[v] & pins
            if not adjacent or (len(adjacent)==1 and adjacent<=tips):
                optional.add(v)
    components = []
    while optional:
        group = [optional.pop()]
        for v in group:
            extra = NEAR[v] & optional
            group.extend(extra)
            optional.difference_update(extra)
        components.append(set(group))
    choices = [[set()]+[g for g in components if NEAR[t]&g] for t in sorted(tips)]
    possible = pins.union(*(g for slot in choices for g in slot))
    upper = -1
    for selected in product(*choices):
        reach = pins.union(*selected)
        odd = sum(v.bit_count()%2 for v in reach)
        upper = max(upper, min(len(reach),2*min(odd,len(reach)-odd)+1)-1)
    return possible,upper


def main():
    depth,seconds=map(int,sys.argv[1:3])
    donor,a,b=parent()
    core=donor[a:b+1]
    assert core[-1]==114
    out=HERE/f"tail-depth{depth}.jsonl"
    rows={r["id"]:r for r in map(json.loads,out.read_bytes().splitlines())} if out.exists() else {}
    volumes=ProofVolumes(HERE/f"tail-depth{depth}-proofs.zip")
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        tools=closure.cube.rebuild.masks.compilers(work)
        for p,stopped in leaves(core,depth):
            extension=p[len(core):]
            key=("stop-" if stopped else "free-")+"-".join(map(str,extension))
            if key in rows and "--unvisited" in sys.argv[3:]:
                continue
            if rows.get(key,{}).get("status") in ("excluded","witness","capacity"):
                continue
            possible,bound=allowed_and_bound(p,stopped)
            job=dict(id=key,path=p,dimension=9,target=191,blocks=[(0,len(p)-1)],
                     extension=extension,stopped=stopped,edge_upper=bound)
            if bound<job["target"]:
                row={k:v for k,v in job.items() if k!="path"}
                row["status"]="capacity"
            else:
                with patch.object(closure.degree_model,"possibilities",return_value=possible):
                    row=closure.decision(job,seconds,work,tools,volumes)
            if row["status"]=="witness":
                q=row["path"]
                closure.cube.verify(q)
                assert set(p)<=set(q) and (not stopped or p[-1] in (q[0],q[-1]))
                assert closure.shape(q) not in closure.records(9)[1]
            with out.open("a",encoding="utf8") as log:
                log.write(json.dumps(row,separators=(",",":"))+"\n")
            print(key,row["status"],flush=True)
            if row["status"]=="witness":
                break

if __name__=="__main__":
    main()
