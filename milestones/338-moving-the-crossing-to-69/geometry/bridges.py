"""Construct 34-edge alternatives from intervals of placed opposite paths."""
from itertools import groupby
from pathlib import Path
import json
import sys
import gzip
from collections import Counter

HERE=Path(__file__).resolve().parent
ROUND=HERE.parent
M=ROUND.parent
PRIOR=M/'337-shortening-the-longer-return'
P=M/'336-removing-the-native-extension/next'
sys.path.insert(0,str(P))
from intervals import options,recombine,read,mask,N,far_components


def flip(v):
    return (v&31)|((1-(v>>5&1))<<6)|((1-(v>>6&1))<<5)


def generate():
    components=far_components()
    occupied=[]
    for f in sorted(HERE.glob('near-184-*.json'))+sorted((PRIOR/'geometry').glob('other-tip-*.json')):
        occupied.append((f.name,read(f)['vertices']))
    for source in read(P/'eight-seeds.json'):
        f=M/'334-rebuilding-all-long-returns/near'/source['source_file']
        occupied.append((f.name,read(f)['vertices']))
    for source in read(M/'334-rebuilding-all-long-returns/near/bank-191.json.gz')['exact_two_returns']['13-35']:
        occupied.append(('archive191-'+str(source['archive_index']),source['vertices']))
    for name,seq in occupied:
        for far,run in groupby(seq,lambda v:v>>8):
            if not far:continue
            p=tuple(v-256 for v in run)
            components.setdefault(min(p,p[::-1]),name)
            reflected=tuple(map(flip,p))
            components.setdefault(min(reflected,reflected[::-1]),name+' reflected')
    for p,source in tuple(components.items()):
        m=mask(p)
        for k in range(1,len(p)-1):
            u=p[k-1]^p[k]^p[k+1]
            if m>>u&1 or (m&N[u]).bit_count()!=2:continue
            s=p[:k]+(u,)+p[k+1:]
            components.setdefault(s,f'{source} square {p[k]+256} to {u+256}')
    return components


def main():
    q=read(P/'paths-34.json.gz')
    a,b=read(M/'331-rebuilding-the-longer-return/census.json')['fixed']
    short,=read(M/'331-rebuilding-the-longer-return/maximum-18.json.gz')
    components=generate()
    libraries={}
    qualified=[]
    for i,p in enumerate(q):
        tips=p[0],p[-1]
        if not {26,122}&set(tips) or {69,82,88}&set(tips):continue
        arms=[[42]+a,b,short,p]
        if tips not in libraries:libraries[tips]=options(arms[:3]+[tips],components)
        interior=mask(p[1:-1])
        B,T=({key:[r for r in rows if not r[1]&interior] for key,rows in lib.items()}
             for lib in libraries[tips])
        answer,count=recombine(arms,B,T,180)
        if answer:
            qualified.append(dict(index34=i,**answer))
            print(i,tips,answer['edges'],flush=True)
    (HERE/'intervals.json.gz').write_bytes(gzip.compress(
        (json.dumps(dict(components=len(components),qualified=qualified),separators=(',',':'))+'\n').encode(),mtime=0))
    print(len(components),len(libraries),Counter(r['edges'] for r in qualified))


if __name__=='__main__':
    main()
