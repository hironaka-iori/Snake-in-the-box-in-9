"""Repair a long opposite-facet arm and regrow the remaining two terminal pieces."""
from collections import deque
from itertools import groupby
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import subprocess
import sys
from time import monotonic

HERE = Path(__file__).resolve().parent
M = HERE.parents[1]
PRIOR = M / '322-shortening-the-retained-arm'
sys.path.insert(0,str(PRIOR/'windows'))
from return_grafts import short_routes
from windows import DONORS
sys.path.insert(0,str(PRIOR/'audit'))
from native_return_families import charts, pieces
sys.path.insert(0,str(PRIOR/'fold'))
from folded_lift import check_path
_spec=spec_from_file_location('fold_joins323',PRIOR/'fold/joins.py')
_joins=module_from_spec(_spec)
_spec.loader.exec_module(_joins)
CSC,word=_joins.CSC,_joins.word

NEIGHBOURS=[{v^(1<<k) for k in range(8)} for v in range(256)]
ALL=set(range(256))


def read(path):
    return json.loads(path.read_bytes())


def partners(donor):
    """Align the archived 191-edge paths to this specific labelled donor."""
    bank=read(M.parent/'work/bank9.json')
    rows=read(PRIOR/'windows/attainment.json')[f'{donor}-0-96']['exact_native_placements']
    dest=DONORS[donor]
    results=[]
    for row in rows:
        line=bank[row['index']]['vertex_sequence'][::(-1 if row['orientation'] else 1)]
        i=row['start'];seg=line[i:i+len(dest)]
        source_axes=list(dict.fromkeys(a^b for a,b in zip(seg,seg[1:])))
        target_axes=list(dict.fromkeys(a^b for a,b in zip(dest,dest[1:])))
        source_axes+=list({1<<j for j in range(9)}-set(source_axes))
        target_axes.append(256)
        def mapped(v):
            return dest[0]^sum(t for s,t in zip(source_axes,target_axes) if (v^seg[0])&s)
        seq=list(map(mapped,line))
        assert seq[i:i+len(dest)]==dest
        parts=[list(g) for _,g in groupby(seq,key=lambda v:v>>8)]
        other,=[p for p in parts if p[0]>=256]
        assert len(other)==95
        results.append([v-256 for v in other])
    return results


def routes(core,run,limit,old):
    middle=set()
    for p in old:
        parts=[list(g) for _,g in groupby(p,key=lambda x:x>>8)]
        for b in parts:
            if b[0]<256:continue
            for orient in (b,b[::-1]):
                if orient[0]==256+core[-1] and orient[-1]==256+run[0]:
                    middle.add(tuple(v-256 for v in orient))
    middle.update(map(tuple,short_routes(core,run,limit)))
    for bridge in sorted(middle,key=lambda x:(len(x),x)):
        base=core+[256+v for v in bridge]+run+[256+run[-1]]
        try:check_path(base,9)
        except ValueError:continue
        yield base
        extra=256+core[0]
        if all((extra^v).bit_count()>=2 for v in base[1:]):
            yield [extra]+base


def attach(base,templates,budget):
    """Connect a terminal tip to an arbitrary internal donor interval by a shortest legal path."""
    root=base[-1]-256
    native={v for v in base if v<256}
    fixed={v-256 for v in base[:-1] if v>=256}
    blocked=native|fixed|set().union(*(NEIGHBOURS[v] for v in fixed))
    available=(ALL-blocked)|{root}
    candidates=set()
    for seq in templates:
        for ok,group in groupby(seq,key=available.__contains__):
            if not ok:continue
            interval=list(group)
            if len(interval)<8:continue
            for oriented in (interval,interval[::-1]):
                for left in (0,1,2,4,7):
                    for right in (0,1,3):
                        part=oriented[left:len(oriented)-right]
                        if len(part)>=8 and root not in part[1:] and (part[0]==root or not NEIGHBOURS[root].intersection(part[1:])):
                            candidates.add(tuple(part))
    seeds=[]
    for part in sorted(candidates,key=lambda a:(-len(a),a))[:budget]:
        v=part[0]
        if v==root:
            joined=base+[256+x for x in part[1:]]
        else:
            blocked_part=set(part[1:])|set().union(*(NEIGHBOURS[x] for x in part[1:]))
            free=(available-blocked_part)|{v,root}
            parent={root:None};queue=deque([root])
            while queue and v not in parent:
                x=queue.popleft()
                for y in sorted(NEIGHBOURS[x]&free-parent.keys()):
                    parent[y]=x;queue.append(y)
            if v not in parent:continue
            connector=[v]
            while connector[-1]!=root:connector.append(parent[connector[-1]])
            joined=base+[256+x for x in connector[-2::-1]]+[256+x for x in part[1:]]
        seeds.append(joined)
    return seeds


def validate(p,core):
    check_path(p,9)
    native=[(x,list(g)) for x,g in groupby(p,key=lambda v:v>>8)]
    assert any(t==0 and (run==core or run==core[::-1]) for t,run in native)
    assert any(t==0 and len(run)>=3 and run!=core and run!=core[::-1]
               for t,run in native[1:-1])
    return [len(g)-1 for _,g in native]


def main(a):
    start=monotonic()
    core=DONORS[a.donor][a.offset:a.offset+a.edges+1]
    assert len(core)==a.edges+1
    old=[r['vertices'] for r in read(PRIOR/'fold/returns-return-seeds-52-191-166-30000.json')['witnesses']
         if r['edges']==179]
    templates=partners(a.donor)
    for p in old:
        templates.extend([[x-256 for x in g] for t,g in groupby(p,key=lambda x:x>>8) if t])
    returns={tuple(pieces(set(row['other']))[0]) for row in charts(core,False)
             if len(pieces(set(row['other'])))==1}
    rank={};base_count=0
    for run in sorted(returns):
        for c in (core,core[::-1]):
            for r in (list(run),list(run[::-1])):
                for base in routes(c,r,a.routes,old):
                    base_count+=1
                    for orient in (base,base[::-1]):
                        if orient[-1]<256:continue
                        seeds=[orient]+attach(orient,templates,a.repairs)
                        for q in sorted(seeds,key=lambda x:(-len(x),x))[:3]:
                            shape=min(word(q),word(q[::-1]))
                            if shape not in rank:rank[shape]=q
    if a.resume:
        for saved in HERE.glob(f'construction-{a.donor}-{a.offset}-{a.edges}-*.json'):
            q=read(saved)['vertices']
            validate(q,core)
            rank.setdefault(min(word(q),word(q[::-1])),q)
    seeds=sorted(rank.values(),key=lambda q:(-len(q),q))
    if not seeds:raise ValueError('no compatible seeds')
    # Mix improved seeds and distinct bridge geometries to retain different terminal choices.
    options=seeds[:a.seeds]
    if len(seeds)>a.seeds:
        options+=seeds[a.seeds::max(1,(len(seeds)-a.seeds)//30)][:30]
    for q in options:validate(q,core)
    baseline=options[0]
    print('verified graft',a.donor,a.offset,a.edges,len(baseline)-1,flush=True)
    checkpoint=HERE/f'graft-{a.donor}-{a.offset}-{a.edges}.json'
    if not checkpoint.exists() or read(checkpoint)['edges']<len(baseline)-1:
        checkpoint.write_text(json.dumps(dict(donor=a.donor,offset=a.offset,retained=a.edges,
            edges=len(baseline)-1,vertices=baseline,native_window=core,facet_runs=validate(baseline,core),
            candidate_pairs=len(baseline)*(len(baseline)-1)//2),separators=(',',':'))+'\n')
    with TemporaryDirectory() as raw:
        tmp=Path(raw);inp=tmp/'input';out=tmp/'out';exe=tmp/'search.exe'
        inp.write_text('\n'.join(','.join(map(str,q)) for q in options))
        subprocess.run([CSC,'/nologo','/optimize+',f'/out:{exe}',HERE/'TwoEnds.cs'],check=True)
        subprocess.run(list(map(str,[exe,inp,out,a.width,a.seconds,a.seed])),check=True)
        data=out.read_text().splitlines()
    idx,rounds,states=map(int,data[0].split())
    p=list(map(int,data[1].split(',')))
    facet_runs=validate(p,core)
    result=dict(donor=a.donor,offset=a.offset,retained=a.edges,edges=len(p)-1,vertices=p,facet_runs=facet_runs,
                native_window=core,return_paths=sorted(returns),base_count=base_count,unique_seeds=len(seeds),
                starting_edges=len(seeds[0])-1,ancestor=options[idx],beam_width=a.width,search_rounds=rounds,
                beam_states=states,beam_seconds=a.seconds,seed=a.seed,elapsed=monotonic()-start,
                candidate_pairs=len(p)*(len(p)-1)//2)
    dest=HERE/f'construction-{a.donor}-{a.offset}-{a.edges}-{a.seed}.json'
    if not dest.exists() or read(dest)['edges']<=len(p)-1:
        dest.write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(dest.name,'edges',len(p)-1,'from',len(seeds[0])-1,'facet runs',facet_runs,'states',states,flush=True)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('donor',type=int);ap.add_argument('offset',type=int);ap.add_argument('edges',type=int)
    ap.add_argument('--width',type=int,default=96);ap.add_argument('--seconds',type=int,default=7)
    ap.add_argument('--routes',type=int,default=5);ap.add_argument('--repairs',type=int,default=35)
    ap.add_argument('--seeds',type=int,default=100);ap.add_argument('--seed',type=int,default=323)
    ap.add_argument('--resume',action='store_true')
    main(ap.parse_args())
