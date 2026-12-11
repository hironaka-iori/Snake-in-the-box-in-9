"""Independently validate the ordered constructions saved anywhere in Round 332."""
from hashlib import sha256
from itertools import groupby
from pathlib import Path
import json
from placements import HERE,M,PRIOR,read


def verify(p,n):
    assert len(p)==len(set(p)) and all(type(v)==int and 0<=v<1<<n for v in p)
    adjacent=0
    for j,v in enumerate(p):
        for i in range(j):
            near=(v^p[i]).bit_count()==1
            assert near==(i+1==j)
            adjacent+=near
    assert adjacent==len(p)-1
    return dict(dimension=n,edges=len(p)-1,distinct_vertices=len(set(p)),
                compared_pairs=len(p)*(len(p)-1)//2,adjacent_pairs=adjacent,
                ordered_sha256=sha256(b''.join(v.to_bytes(2,'little') for v in p)).hexdigest())


def word(p):
    def normal(q):
        names={}
        return tuple(names.setdefault(v^w,len(names)) for v,w in zip(q,q[1:]))
    return min(normal(p),normal(p[::-1]))


def visit(x,key):
    if isinstance(x,list):
        for i,row in enumerate(x):
            if isinstance(row,(dict,list)):
                yield from visit(row,f'{key}[{i}]')
    if isinstance(x,dict):
        p=x.get('vertices')
        if isinstance(p,list) and len(p)>=100 and all(type(i)==int for i in p):
            yield key,x,p
        for k,row in x.items():
            if isinstance(row,(dict,list)):
                yield from visit(row,f'{key}/{k}')


def main():
    base=HERE.parent
    fixed=read(PRIOR/'census.json')['fixed']
    options={frozenset(v):i for i,v in enumerate(read(PRIOR/'maximum-59.json.gz'))}
    short,=read(PRIOR/'maximum-18.json.gz')
    bank={word(r['vertex_sequence']):i for i,r in enumerate(read(M.parent/'work/bank9.json'))}
    out={}
    for file in sorted(base.rglob('*.json')):
        if 'runs' in file.parts or file.name=='witness-replay.json':continue
        document=read(file)
        if file.name=='small-squares.json':
            for d in document:
                for category,examples in d['examples'].items():
                    for k,p in examples.items():
                        out[f'{file.name}/Q{d["dimension"]}/{category}/{k}']=verify(p,d['dimension'])
            continue
        for item,r,p in visit(document,file.relative_to(base).as_posix()):
            result=verify(p,9)
            if 'edges' in r:assert r['edges']==result['edges']
            runs=[list(g) for _,g in groupby(p,lambda v:v>>8)]
            native=[]
            for j,q in enumerate(runs):
                if q[0]>=256:continue
                sites=set(q)
                role='other'
                for arm in fixed:
                    if set(arm)<=sites:role=f'{len(arm)-1}-edge fixed arm'
                if sites==set(short):role='13-edge short return'
                lid=options.get(frozenset(sites))
                if lid is not None:role='35-edge long return'
                native.append(dict(run_number=j,role=role,edges=len(q)-1,tips=[q[0],q[-1]],
                                   nonterminal=0<j<len(runs)-1,long_id=lid))
            result.update(native_runs=native,isometric_191_record=bank.get(word(p)))
            index=next((r[k] for k in ('long','index','long_index') if k in r),None)
            if file.name=='bounded-witness-191-946e86ba69b7.json':
                F=int(read(HERE/'far-alignments.json.gz')[507]['far_hex'],16)
                actual_F=sum(1<<(v-256) for v in p if v>=256)
                assert (F&~actual_F).bit_count()<=3 and (actual_F&~F).bit_count()<=3
                result.update(actual_far_losses=(F&~actual_F).bit_count(),actual_far_gains=(actual_F&~F).bit_count())
                r={**r,'arms':[42]}
                index=569
            if index is not None:
                requested=(r.get('arms',r.get('extensions')) if 'extension' not in r else
                           {'42':[42],'193':[193],'both':[42,193],'none':[]}[r['extension']])
                if requested is not None:
                    expected=[frozenset(fixed[0])|({42} if 42 in requested else set()),
                              frozenset(fixed[1])|({193} if 193 in requested else set()),
                              frozenset(short),next(s for s,i in options.items() if i==index)]
                    actual={frozenset(q) for q in runs if q[0]<256}
                    assert actual==set(expected)
                    internal={frozenset(q) for q in runs[1:-1] if q[0]<256}
                    assert set(expected[2:])<=internal
                    result.update(exact_native_components=True,requested_extensions=requested,long_id=index)
            out[item]=result
    (HERE/'witness-replay.json').write_text(json.dumps(out,indent=1)+'\n',encoding='utf8',newline='\n')
    print('Q9',[(k,r['edges']) for k,r in out.items() if r['dimension']==9],
          'lower-dimensional examples',sum(r['dimension']<9 for r in out.values()))


if __name__=='__main__': main()
