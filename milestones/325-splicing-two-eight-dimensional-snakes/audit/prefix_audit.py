"""Independently reconstruct saved splice witnesses and verify placement totals."""
from collections import Counter
from functools import cache
import gzip
from itertools import combinations
import json
from math import comb, factorial
from pathlib import Path

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]


def read(p):
    return json.loads(p.read_bytes())


def induced(path,dim):
    positions={v:i for i,v in enumerate(path)}
    assert len(positions)==len(path) and all(0<=v<1<<dim for v in path)
    for i,v in enumerate(path):
        adjacent={positions[v^(1<<b)] for b in range(dim) if v^(1<<b) in positions}
        assert adjacent=={j for j in (i-1,i+1) if 0<=j<len(path)}


def reconstruct(a,b,dimension,witness):
    cube=1<<dimension
    perm=witness['permutation']
    t=witness['translation']
    assert sorted(perm)==list(range(dimension)) and 0<=t<cube
    placed=[t^sum(1<<perm[k] for k in range(dimension) if v&(1<<k)) for v in b]
    path=witness['vertices']
    induced(path,dimension+1)
    psets=[set(a),{cube+v for v in placed}]
    assert set(path)<=psets[0]|psets[1]
    endpoints={path[0],path[-1]}
    ports={p%cube for p,q in zip(path,path[1:]) if p^q==cube}
    from_marks={tuple(sorted((u,u+cube))) for u in ports}
    marks=[]
    for layer,parent in enumerate((a,placed)):
        odd=False
        marks_in_layer=[]
        for i,v in enumerate(parent):
            site=v+layer*cube
            if site in endpoints:
                odd=not odd
                marks_in_layer.append([i,'endpoint'])
            if v in ports:
                odd=not odd
                marks_in_layer.append([i,'crossing'])
            if odd:
                assert i<len(parent)-1
                from_marks.add(tuple(sorted((site,parent[i+1]+layer*cube))))
        assert not odd
        marks.append(marks_in_layer)
    assert from_marks=={tuple(sorted(edge)) for edge in zip(path,path[1:])}
    used=set(path)
    holes_a=[i for i,v in enumerate(a) if v not in used]
    holes_b=[i for i,v in enumerate(placed) if v+cube not in used]
    overlap=len(set(a)&set(placed))
    assert len(path)-1==witness['edges'] and len(ports)==witness['crossings']
    assert holes_a==witness['hole_positions_a'] and holes_b==witness['hole_positions_b']
    assert overlap==witness['full_overlap']
    return dict(edges=len(from_marks),full_overlap=overlap,crossings=sorted(ports),ends=sorted(endpoints),
                deleted_vertices=len(holes_a)+len(holes_b),prefix_marks=marks)


def known_control():
    r=read(M/'246-eight-dimensional-parents/comparison.json')['one_crossing_pairs'][0]
    a,b=r['long'],r['short']
    assert a[0]==b[0]==0 and set(a)&set(b)=={0}
    p=a[::-1]+[v+256 for v in b]
    witness=dict(vertices=p,edges=len(p)-1,crossings=1,full_overlap=1,permutation=list(range(8)),
                 translation=0,hole_positions_a=[],hole_positions_b=[])
    checked=reconstruct(a,b,8,witness)
    assert checked['edges']==191
    return checked


@cache
def triple_histogram(path):
    count=Counter()
    for a,b,c in combinations(path,3):
        signature=tuple(sorted(((a^b).bit_count(),(a^c).bit_count(),(b^c).bit_count())))
        count[signature]+=1
    return count


def third_moment(a,b,n):
    source=triple_histogram(tuple(a))
    target=triple_histogram(tuple(b))
    total=0
    for (x,y,z),count in source.items():
        common=(x+y-z)//2
        blocks=(common,x-common,y-common,n-x-y+common)
        stabiliser={1:6,2:2,3:1}[len({x,y,z})]
        for size in blocks:
            stabiliser*=factorial(size)
        total+=count*target[x,y,z]*stabiliser
    return total


def relative_permutation(rank,n):
    available=list(range(n))
    result=[]
    for b in range(n-1,-1,-1):
        idx,rank=divmod(rank,factorial(b))
        result.append(available.pop(idx))
    return result


def ledger_evidence(ledger):
    dimension=ledger['dimension']
    cube=1<<dimension
    for path in ledger['labels'].values():
        induced(path,dimension)
    report={}
    for key,r in ledger['cases'].items():
        a,b=ledger['labels'][r['a']],ledger['labels'][r['b']]
        prefix=r['rank_end']
        cap=factorial(dimension)
        hist={int(k):v for k,v in r['histogram'].items()}
        assert 0<=prefix<=cap and sum(hist.values())==prefix*cube
        # Each full translation group sends each site in B to each site in A once.
        assert sum(i*v for i,v in hist.items())==prefix*len(a)*len(b)
        floor=r.get('minimum_full_overlap',1)
        ceiling=min(r.get('maximum_full_overlap',8 if key.endswith('|100') and r['a']==r['b']=='donor-20' else 256),
                    2*(len(a)+len(b)-1-r['target'])+1)
        assert r['candidate_frames']==sum(v for i,v in hist.items() if floor<=i<=ceiling)
        ev=dict(permutations=prefix,placements=prefix*cube,total_permutations=cap,
                tested_overlap_floor=floor,tested_overlap_ceiling=ceiling,frames=r['candidate_frames'],positive=r['successful_frames'],
                fully_enumerated=prefix==cap)
        assert 0<=r['successful_frames']<=r['candidate_frames']
        if prefix==cap:
            lhs=sum(comb(i,3)*v for i,v in hist.items())
            rhs=third_moment(a,b,dimension)
            assert lhs==rhs
            ev['third_binomial_overlap_moment']=rhs
        if 'witness' in r:
            ev['prefix_check']=reconstruct(a,b,dimension,r['witness'])
            assert ev['prefix_check']['edges']>=r['target']
        if 'alignment_counts' in r:
            path=HERE.parent/r['alignment_counts']
            contents=gzip.decompress(path.read_bytes())
            parsed=[line.split() for line in contents.decode('ascii').splitlines()]
            # The writer atomically replaces frame counts before the main ledger.
            saved=[line for line in parsed if int(line[1])<prefix]
            totals=[0,0,0]
            last=None
            materialised=0
            for line in saved:
                if line[0]=='P':
                    _,rank,frames,successes,states=line
                    point=(int(rank),)
                    contribution=(int(frames),int(successes),int(states))
                else:
                    kind,rank,t,overlap,result,states=line
                    point=int(rank),int(t)
                    contribution=(1,int(result) if kind=='F' else int(int(result)>=r['target']),int(states))
                    if len(saved)<=3000:
                        perm=relative_permutation(int(rank),dimension)
                        placed={int(t)^sum(1<<perm[k] for k in range(dimension) if v&(1<<k)) for v in b}
                        assert len(placed&set(a))==int(overlap)
                        materialised+=1
                assert last is None or last<point
                last=point
                totals=[u+v for u,v in zip(totals,contribution)]
            assert totals==[r['candidate_frames'],r['successful_frames'],r['states']]
            ev.update(audit_rows=len(saved),directly_reconstructed_overlaps=materialised)
        report[key]=ev
    return report


def main():
    ledgers={p.name:ledger_evidence(read(p)) for p in sorted(HERE.parent.glob('*-results.json'))}
    checked=dict(known_control=known_control(),result_ledgers=ledgers)
    (HERE/'prefix-evidence.json').write_text(json.dumps(checked,indent=2)+'\n',encoding='utf8',newline='\n')
    print('control',checked['known_control']['edges'],'decisions',[(k,len(v)) for k,v in ledgers.items()])


if __name__=='__main__':
    main()
