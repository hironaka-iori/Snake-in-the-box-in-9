"""Recover donor 59's original coordinates from a canonical threshold witness."""
from itertools import groupby
import json
from replay import HERE, M, analyse, induced, read


def orient(walk):
    axis={}
    return tuple(axis.setdefault(u^v,len(axis)) for u,v in zip(walk,walk[1:]))


def isometry(source,target):
    if orient(source)!=orient(target):
        return None
    axes=dict(zip((u^v for u,v in zip(source,source[1:])),(u^v for u,v in zip(target,target[1:]))))
    if len(axes)!=8:
        return None
    def translate(v):
        return target[0]^sum(w for b,w in axes.items() if (source[0]^v)&b)
    assert [translate(v) for v in source]==target
    return translate,[axes[1<<b].bit_length()-1 for b in range(8)],translate(0)


def main():
    catalogue=read(HERE.parent/'native-59-5-91.json')
    source_ledger=read(HERE.parent/'thresholds.json')
    exact=HERE.parent/'exact-lengths.json'
    choices=[(r.get('edges',len(r.get('path',[]))-1),h,k,r)
             for rows in [source_ledger,read(exact) if exact.exists() else {}]
             for h,p in rows.items() for k,r in p.items() if r['status']=='witness']
    if not choices:
        return
    length,h,key,receipt=max(choices,key=lambda row:row[0])
    donor,=[r['path'] for r in read(M/'248-rooted-arm-capacity/parents.json')['rows'] if r['donor_index']==59]
    core=donor[5:]
    run=catalogue[h]['run']
    E=len(core)
    embeddings=[iso for r in (run,run[::-1]) for i in range(len(r)-E+1)
                if (iso:=isometry(r[i:i+E],core))]
    assert embeddings
    transform,axes,shift=embeddings[0]
    path=[transform(v%256)+(v//256)*256 for v in receipt.get('vertices',receipt.get('path'))]
    if not any(path[i:i+E]==core for i in range(len(path)-E+1)):
        path.reverse()
    match=next(i for i in range(len(path)-E+1) if path[i:i+E]==core)
    out=analyse(path)
    assert out['edges']==length and out['mask']==h
    runs=[dict(facet=v,vertices=list(g)) for v,g in groupby(path,key=lambda x:x//256)]
    for run in runs:
        run['edges']=len(run['vertices'])-1
    existing={}
    canonical_word=min(orient(path),orient(path[::-1]))
    for other in sorted((M/'323-return-at-91/construct').glob('construction-*.json')):
        p=read(other)['vertices']
        existing[other.name]=dict(edges=len(p)-1,
            isometric_up_to_reversal=min(orient(p),orient(p[::-1]))==canonical_word)
    out.update(donor=59,offset=5,retained_edges=91,donor_interval=core,position_in_full_snake=match,
        canonical_source_case=key,canonical_to_donor_axis_permutation=axes,canonical_to_donor_xor=shift,
        number_of_interval_embeddings=len(embeddings),runs=runs,vertices=path,earlier_constructions=existing)
    (HERE/'final-91-witness.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8',newline='\n')
    print(length,'mask',h,'runs',[r['edges'] for r in runs],'offset',match,'axes',axes,'xor',shift)


if __name__=='__main__':
    main()
