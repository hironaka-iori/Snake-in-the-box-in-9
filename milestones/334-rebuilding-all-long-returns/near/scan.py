"""Place archived paths on the exact 35-edge marked arm and classify all other native runs."""
from collections import Counter,defaultdict
from hashlib import sha256
from itertools import groupby
from pathlib import Path
from zipfile import ZipFile
import csv
import gzip
import io
import json
import runpy
import sys

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]
G=M/'331-rebuilding-the-longer-return'
sys.path.insert(0,str(M/'333-releasing-a-second-connector/comparison'))
from witnesses import checked


def read(p):
    return json.loads(gzip.decompress(p.read_bytes()) if p.suffix=='.gz' else p.read_bytes())


def inputs(name):
    if name=='191':
        yield from (r['vertex_sequence'] for r in read(M.parent/'work/bank9.json'))
    elif name=='190':
        with ZipFile(M.parent/'work/record_snakes.csv.zip') as z:
            with z.open('snakes_dim9_190.csv') as f:
                for row in csv.DictReader(io.TextIOWrapper(f)):
                    yield list(map(int,row['vertices'].split()))
    elif name=='189':
        d=runpy.run_path(str(M/'309-rebuilding-the-missing-face/transplant/scan.py'))
        yield from d['donors']('pool189')[1]
    elif name=='189-extra':
        f=M/'321-rejoining-a-severed-arm/extended-187-850000-harvest-outside189.txt.gz'
        with gzip.open(f,'rt') as stream:
            for line in stream:
                p=[0]
                for c in line.strip():p.append(p[-1]^(1<<(ord(c)-ord('a'))))
                assert len(p)==190
                yield p
    elif name=='188':
        with gzip.open(M/'300-recutting-188/audit/exact-188.jsonl.gz','rt') as stream:
            for line in stream:
                p=json.loads(line)['path']
                assert len(p)==189
                yield p


def isos(path,arm):
    for axis in range(9):
        blocks=[list(g) for _,g in groupby(path,lambda v:v>>axis&1)]
        for j,r in enumerate(blocks):
            if len(r)!=len(arm):continue
            for q in (arm,arm[::-1]):
                perm={axis:8}
                for s,t,u,v in zip(r,r[1:],q,q[1:]):
                    a=(s^t).bit_length()-1;b=(u^v).bit_length()-1
                    if a in perm:
                        if perm[a]!=b:break
                    elif b in perm.values():break
                    else:perm[a]=b
                else:
                    unknown=set(range(9))-set(perm)
                    assert len(unknown)==1
                    perm[unknown.pop()]=(set(range(9))-set(perm.values())).pop()
                    ax=[perm[k] for k in range(9)]
                    points=[0]
                    for k in ax:points += [w^(1<<k) for w in points]
                    shift=q[0]^points[r[0]]
                    placed=[points[x]^shift for x in path]
                    assert [points[x]^shift for x in r]==q
                    yield placed,dict(source_axis=axis,source_block=j,axis_images=ax,shift=shift)


def short_twelves(sites):
    def paths(p):
        if len(p)==13:
            if p[0]<p[-1]:yield p
            return
        for v in sorted(sites-set(p)):
            if (v^p[-1]).bit_count()==1 and all((v^u).bit_count()!=1 for u in p[:-1]):
                yield from paths(p+[v])
    all_paths=sorted(p for s in sites for p in paths([s]))
    assert len(all_paths)==11
    return all_paths


def main(bank):
    data=read(G/'census.json')
    a,b=data['fixed'];a=[42]+a
    short,long=(set(r['sites']) for r in data['regions'])
    assert len(short)==18 and len(long)==59
    alt12={frozenset(r):i for i,r in enumerate(short_twelves(short))}
    max35={frozenset(q):i for i,q in enumerate(read(G/'maximum-59.json.gz'))}
    seen=0;placed=0;both=0;ohist=Counter();labels=defaultdict(list)
    for idx,p in enumerate(inputs(bank)):
        seen+=1
        for q,iso in isos(p,b):
            placed+=1
            runs=[list(g) for _,g in groupby(q,lambda v:v>>8)]
            native=[(i,r) for i,r in enumerate(runs) if r[0]<256]
            if not any(set(r)==set(a) for i,r in native):continue
            both+=1
            others=[(i,r) for i,r in native if set(r) not in (set(a),set(b))]
            sh=[(i,r) for i,r in others if set(r)<=short and i not in (0,len(runs)-1)]
            lg=[(i,r) for i,r in others if set(r)<=long and i not in (0,len(runs)-1)]
            ohist[len(others),len(sh),len(lg)]+=1
            if len(others)!=2 or len(sh)!=1 or len(lg)!=1:continue
            (si,s),(li,l)=sh[0],lg[0]
            label=f'{len(s)-1}-{len(l)-1}'
            sx=alt12.get(frozenset(s));lx=max35.get(frozenset(l))
            h=sha256(','.join(map(str,q)).encode()).hexdigest()[:12]
            labels[label].append(dict(archive_index=idx,**iso,short_index_if_12=sx,long_index_if_35=lx,
               short_tips=[s[0],s[-1]],long_tips=[l[0],l[-1]],short=s,long=l,vertices=q,
               sha256_prefix=h,pairs=checked(q,9),edges=len(q)-1))
    out=dict(bank=bank,archive_paths=seen,placed_marked_arm=placed,both_fixed_arms=both,
             other_run_histogram={','.join(map(str,k)):v for k,v in sorted(ohist.items())},
             exact_two_returns={k:v for k,v in sorted(labels.items())})
    (HERE/f'bank-{bank}.json.gz').write_bytes(gzip.compress(json.dumps(out,separators=(',',':')).encode(),mtime=0))
    print(bank,seen,placed,both,Counter({k:len(v) for k,v in labels.items()}),flush=True)


if __name__=='__main__':
    for bank in sys.argv[1:]:main(bank)
