"""Recount the gap assignments and ordered port triple multiplicities."""
from collections import Counter,defaultdict
from functools import cache
from hashlib import sha256
from itertools import groupby
from math import factorial,prod
import json
from replay import HERE, M, induced, native_key, occupancy, read

G=HERE.parent/'grafts'


def key(a,r):
    p,x,_=native_key(tuple(a),set(r))
    return sha256(bytes(sorted(p+x))).hexdigest()[:24]


def shapes():
    donors={r['donor_index']:r['path'] for r in read(M/'248-rooted-arm-capacity/parents.json')['rows']
            if r['donor_index'] in (30,49,59,69,73)}
    expected=defaultdict(set)
    for donor,line in donors.items():
        for i in range(len(line)-91):
            _,cases=occupancy(line[i:i+92])
            for h,r in cases.items():
                other=set(r['other'])
                if any(not any((v^w).bit_count()==1 for w in other) for v in other):
                    continue
                expected[h].add(f'{donor}-{i}-91')
    return expected


def signature(a,b,c):
    return (a^b).bit_count(),(a^c).bit_count(),(b^c).bit_count()


@cache
def multiplicity(s):
    x,y,z=s
    u=(x+y-z)//2
    return prod(map(factorial,(u,x-u,y-u,8-x-y+u)))


@cache
def options(path,minimum,max_native):
    n=len(path)
    counts=defaultdict(Counter)
    for h in range(1,n-1):
        base=n+1-h
        if base+max_native<minimum:
            break
        for i in range(1,n-h):
            for mid,end in (((0,i-1),(i+h,n-1)),((i+h,n-1),(0,i-1))):
                if mid[0]==mid[1]:
                    continue
                for u,v in (mid,mid[::-1]):
                    for y in set(end):
                        counts[base][signature(path[u],path[v],path[y])]+=1
    return counts


def witness(row,native,donors):
    line=row['vertices']
    induced(line,9)
    runs=[list(g) for _,g in groupby(line,key=lambda v:v//256)]
    assert len(runs)==4 and runs[0][0]<256
    selected=native[row['native']]
    assert runs[0] in (selected['main'],selected['main'][::-1])
    assert runs[2] in (selected['returned'],selected['returned'][::-1])
    p=donors[row['donor']]['path']
    perm=row['axis_permutation']
    assert sorted(perm)==list(range(8))
    mapped=[256+(row['translation']^sum(1<<perm[k] for k in range(8) if v>>k&1)) for v in p]
    for run,coordinates in ((runs[1],row['middle_indices']),(runs[3],row['terminal_indices'])):
        a,b=coordinates
        step=1 if b>=a else -1
        assert run==[mapped[i] for i in range(a,b+step,step)]
    assert len(line)-1==row['edges']
    return dict(edges=row['edges'],horizontal_runs=[len(r)-1 for r in runs],donor=donors[row['donor']]['name'])


def main():
    expected=shapes()
    overall={}
    for source in sorted(G.glob('*.json')):
        data=read(source)
        if 'source_file' in data:
            base=read(G/data['source_file'])
            overall[source.name]=dict(maxima={k:witness(r,base['native'],base['opposite']) for k,r in data['maximum'].items()})
            continue
        native,bank=data['native'],data['opposite']
        actual={key(r['main'],r['returned']):set(r['windows']) for r in native}
        assert len(actual)==len(native) and actual==expected
        charts=defaultdict(Counter)
        for r in native:
            main_path,ret=r['main'],r['returned']
            for u in (main_path[0],main_path[-1]):
                for v,w in ((ret[0],ret[-1]),(ret[-1],ret[0])):
                    charts[len(main_path)+len(ret)-2][signature(u,v,w)]+=1
        totals=defaultdict(Counter)
        for donor in bank:
            p=tuple(donor['path'])
            induced(p,8)
            for base,sources in options(p,data['floor'],max(charts)).items():
                for s,targets in charts.items():
                    if base+s<data['floor']:
                        continue
                    row=totals[str(base+s)]
                    row['assignments']+=sum(sources.values())*sum(targets.values())
                    for sig,weight in targets.items():
                        hit=weight*sources[sig]
                        row['distance_matches']+=hit
                        row['relative_isometries']+=hit*multiplicity(sig)
        for length,row in data['counts'].items():
            assert all(totals[length][k]==row[k] for k in ('assignments','distance_matches','relative_isometries'))
        overall[source.name]=dict(native_shapes=len(actual),donors=len(bank),
            assignments_recounted=sum(r['assignments'] for r in totals.values()),
            relative_isometries_recounted=sum(r['relative_isometries'] for r in totals.values()),
            witnesses=[witness(r,native,bank) for r in data['witnesses']])
    (HERE/'graft-evidence.json').write_text(json.dumps(overall,indent=2)+'\n',encoding='utf8',newline='\n')
    print('native',len(expected),'ledgers',list(overall))


if __name__=='__main__':
    main()
