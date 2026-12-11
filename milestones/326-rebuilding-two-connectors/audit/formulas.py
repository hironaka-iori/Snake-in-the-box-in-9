"""Reconstruct the six unrestricted-within-mask CNFs from the donor labels."""
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from math import comb
import gzip
import json
import sys

from native import HERE, M, donor, read

# Only the existing DIMACS counter and serialisation conventions are shared.
sys.path.insert(0,str(M/'243-coil-opening'))
from arc_sat import Formula


@lru_cache(maxsize=1)
def caps():
    table=bytearray(65536)
    near=[sum(1<<(v^1<<k) for k in range(4)) for v in range(16)]
    for s in range(1,65536):
        occupied=[v for v in range(16) if s>>v&1]
        linear=all((near[v]&s).bit_count()<=2 for v in occupied)
        if linear:
            remaining=s
            while remaining:
                tips=sum(1<<v for v in occupied if remaining>>v&1 and
                         (near[v]&remaining).bit_count()<=1)
                if not tips:
                    linear=False
                    break
                remaining^=tips
        table[s]=len(occupied) if linear else max(table[s^(1<<v)] for v in occupied)
    assert table[15]==3 and table[255]==5
    return table


def faces(d):
    for axes in combinations(range(8),d):
        mask=sum(1<<k for k in axes)
        offsets=sorted(s for s in range(256) if s&mask==s)
        for lo in range(256):
            if not lo&mask:
                yield [lo+s for s in offsets]


def bounds(f,lits,minimum,maximum,guard):
    if maximum<0 or minimum>len(lits):
        f.clauses.append(guard)
        return
    if maximum<len(lits):
        f.clauses.extend(guard+[-x for x in c] for c in combinations(lits,maximum+1))
    if minimum>0:
        f.clauses.extend(guard+list(c) for c in combinations(lits,len(lits)-minimum+1))


def add_faces(f,x,native):
    for d,cap in [(2,3),(3,5)]:
        for q in faces(d):
            available=[x[v] for v in q if v in x]
            f.clauses.extend([-z for z in c] for c in combinations(available,cap+1))
    table=caps()
    for d in (3,4):
        for q in faces(d):
            potential=sum(1<<k for k,v in enumerate(q) if v in x)
            actual=sum(1<<(8+k) for k,v in enumerate(q) if d==3 and v in native)
            cap=table[potential|actual]-actual.bit_count()
            available=[x[v] for v in q if v in x]
            if cap>=len(available):
                continue
            if comb(len(available),cap+1)>64:
                f.at_most(available,cap)
            else:
                f.clauses.extend([-z for z in c] for c in combinations(available,cap+1))


def replay(row):
    assert row['arm_port']==0 and not row['required_far']
    main=donor()
    return_options=[[36,52,60],[52,60,56],[36,52,60,56]]
    runs=[main,[45,47,63],return_options[row['pair']]]
    if row['singleton']:
        runs.append([42])
    occupied=set().union(*runs)
    degree={v:sum((v^1<<k) in occupied for k in range(8)) for v in occupied}
    f=Formula()
    x={v:f.variable() for v in range(256) if degree.get(v,0)<=1}
    tips={v:f.variable() for v in x}
    f.clauses.append([x[main[0]],x[main[-1]]])
    for run in runs[1:]:
        for v in sorted({run[0],run[-1]}):
            f.clauses.append([x[v]])
    f.exactly([*tips.values(),-x[main[0]],-x[main[-1]]],2-row['singleton'])
    for v,z in x.items():
        neighbours=[x[v^1<<k] for k in range(8) if v^1<<k in x]
        extra=int(v in occupied)
        e=tips[v]
        f.clauses.append([-e,z])
        bounds(f,neighbours,1-extra,2-extra,[-z])
        bounds(f,neighbours,0,1-extra,[-e])
        bounds(f,neighbours,2-extra,len(neighbours),[-z,e])
    threshold=row['minimum']
    for q in (0,1):
        required=(threshold+1)//2+int(threshold%2==0 and q==row['colour'])
        required-=sum(v.bit_count()%2==q for v in occupied)
        lits=[-z for v,z in x.items() if (v+256).bit_count()%2==q]
        f.at_most(lits,len(lits)-required)
    add_faces(f,x,occupied)
    for ring in row['initial_rings']+row['cycle_cuts']:
        sites=set(ring)
        assert len(sites)==len(ring) and any(v>=256 for v in ring)
        assert all(sum((v^1<<k) in sites for k in range(9))==2 for v in ring)
        assert all(v in occupied if v<256 else v-256 in x for v in ring)
        f.clauses.append([-x[v-256] for v in sorted(sites) if v>=256])
    digest=sha256(f'p cnf {f.count} {len(f.clauses)}\n'.encode('ascii'))
    for c in f.clauses:
        digest.update((' '.join(map(str,c))+' 0\n').encode('ascii'))
    assert digest.hexdigest()==row['cnf_sha256']
    proof=HERE.parent/'proofs'/row['proof']
    raw=sha256()
    with gzip.open(proof,'rb') as stream:
        while block:=stream.read(65536):
            raw.update(block)
    assert raw.hexdigest()==row['raw_sha256'] and row['replay'].startswith('VERIFIED UNSAT ')
    return dict(pair=row['pair'],singleton=row['singleton'],minimum=threshold,
                colour=row['colour'],variables=f.count,clauses=len(f.clauses),
                cnf_sha256=digest.hexdigest(),proof_sha256=raw.hexdigest(),
                checked_cycle_cuts=len(row['initial_rings'])+len(row['cycle_cuts']))


def main():
    rows=read(HERE.parent/'decisions.json')
    results=[replay(r) for r in rows if r['status']=='excluded' and
             not r['arm_port'] and not r['required_far']]
    assert {(r['pair'],r['singleton']) for r in results if r['minimum']==191}=={
        (p,s) for p in range(3) for s in (0,1)}
    receipt=dict(four_cube_masks=len(caps()),capacities_sha256=sha256(caps()).hexdigest(),
                 formulas=results)
    (HERE/'formula-replay.json').write_text(json.dumps(receipt,indent=2)+'\n',encoding='utf8',newline='\n')
    print('formula hashes and raw proof hashes matched',len(results))


if __name__=='__main__':
    main()
