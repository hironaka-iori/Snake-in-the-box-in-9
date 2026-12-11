"""Compare complete native components with one strictly longer nonterminal return."""
import argparse
from collections import Counter,defaultdict
from hashlib import sha256
from itertools import groupby,permutations
from pathlib import Path
import gzip
import json

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]


def read(p):
    return json.loads(p.read_bytes())


def axes(p):
    return [(a^b).bit_length()-1 for a,b in zip(p,p[1:])]


def shape(p):
    def signature(q):
        seen={}
        return bytes(seen.setdefault(b,len(seen)) for b in axes(q))
    return min(signature(p),signature(p[::-1]))


def decode(s):
    r=[0]
    for b in s:
        r.append(r[-1]^1<<b)
    return r


def verified(p,n):
    assert len(p)==len(set(p)) and all(0<=v<1<<n for v in p)
    assert all(((a^p[j]).bit_count()==1)==(j==i+1)
               for i,a in enumerate(p) for j in range(i+1,len(p)))


def inputs(n):
    sources={}
    targets={}
    def add(p,name,best=False):
        (targets if best else sources).setdefault(shape(p),(name,p))
    if n==6:
        data=gzip.decompress((M/'272-forty-nine-edge-parents/q6-parents.hex.gz').read_bytes())
        for i,s in enumerate(data.splitlines()):
            p=list(bytes.fromhex(s.decode()))
            add(p,'R272-Q6-'+str(i),len(p)==27)
    if n==7:
        for k,r in read(M/'270-optimal-seven-dimensional-arms/palani-q7.json')['paths'].items():
            add(r['q7_parent'],k,True)
        for f,key in [('q7-parents.json','parents'),('q7-single-crossings.json','q7_shapes')]:
            for i,w in enumerate(read(M/'272-forty-nine-edge-parents'/f)[key]):
                if len(w) in (96,98):
                    add(decode(bytes.fromhex(w)),f+':'+str(i))
    if n==8:
        small=read(M/'248-rooted-arm-capacity/parents.json')['rows']
        for r in small:
            if r['edges']>=94:
                add(r['path'],'donor-'+str(r['donor_index']),r['edges']==98)
        for w,_ in json.loads(gzip.decompress((M/'267-fixed-arm-extensions/donor-paths.json.gz').read_bytes())):
            if len(w)<196:
                add(decode(bytes.fromhex(w)),'R267-'+w[:18]+'-'+sha256(w.encode()).hexdigest()[:10])
        for f in [M/'270-optimal-seven-dimensional-arms/q8-primer-arms.json',
                  M/'272-forty-nine-edge-parents/q8-arms.json']:
            data=read(f)
            for i,w in enumerate(data):
                if len(w) in (192,194):
                    add(decode(bytes.fromhex(w)),f.stem+'-'+str(i))
        for i,r in enumerate(read(M/'276-partners-of-optimal-arms/input-arms.json')['classification'].values()):
            if len(r['path'])<=98:
                add(r['path'],'R276-'+str(i))
    return sources,targets


def signatures(p):
    walk=axes(p)
    names={}
    return bytes(names.setdefault(x,len(names)) for x in walk),list(dict.fromkeys(walk))


def facets(p,n):
    for axis in range(n):
        path=[list(g) for _,g in groupby(p,lambda v:v>>axis&1)]
        for side in (0,1):
            native=[i for i,q in enumerate(path) if (q[0]>>axis)&1==side]
            if len(native)<3:
                continue
            for change in native:
                if change in (0,len(path)-1):
                    continue
                others=[i for i in native if i!=change]
                internal={i for i in others if 0<i<len(path)-1}
                if not internal:
                    continue
                lengths=tuple(sorted(len(path[i]) for i in others))
                all_sites=frozenset(v for i in others for v in path[i])
                ports={v for i in others for v in
                       ([path[i][0]] if i>0 else [])+([path[i][-1]] if i<len(path)-1 else [])}
                yield dict(axis=axis,side=side,runs=path,change=change,others=others,internal=internal,
                           lengths=lengths,sites=all_sites,ports=ports)


def matching(n,sources,targets):
    index=defaultdict(list)
    for target_word,(tname,p) in targets.items():
        for f in facets(p,n):
            for i in f['others']:
                q=f['runs'][i]
                if len(q)!=f['lengths'][-1]:
                    continue
                for a in (q,q[::-1]):
                    sig,used=signatures(a)
                    index[f['lengths'],sig,len(f['runs'][f['change']])].append((a[0],used,f,tname,p))
    counts=Counter()
    best={}
    hits=[]
    for sw,(sname,p) in sources.items():
        for f in facets(p,n):
            src=f['runs'][f['change']]
            a=next(f['runs'][i] for i in f['others'] if len(f['runs'][i])==f['lengths'][-1])
            sig,used=signatures(a)
            src_axes=[f['axis'],*used]
            missing=sorted(set(range(n))-set(src_axes))
            for gain in (1,2):
                for start,tu,g,tname,q in index.get((f['lengths'],sig,len(src)+gain),[]):
                    tw=[g['axis'],*tu]
                    for left in permutations(sorted(set(range(n))-set(tw))):
                        images=[0]*n
                        for i,j in zip(src_axes+missing,tw+list(left)):
                            images[i]=1<<j
                        shift=start
                        for k in range(n):
                            if a[0]>>k&1:
                                shift^=images[k]
                        def point(x):
                            y=shift
                            while x:
                                b=x&-x;y^=images[b.bit_length()-1];x^=b
                            return y
                        if any(point(v) not in g['sites'] for v in f['sites']):
                            continue
                        # The equal-size containment is equality. Match the other retained roles.
                        tgt_internal={frozenset(g['runs'][i]) for i in g['internal']}
                        survivors=[i for i in f['internal'] if frozenset(map(point,f['runs'][i])) in tgt_internal]
                        if not survivors:
                            continue
                        main=max(len(f['runs'][i])-1 for i in f['others']
                                 if any(i!=j for j in survivors))
                        source=list(map(point,src));target=g['runs'][g['change']]
                        drop=set(source)-set(target);add=set(target)-set(source)
                        pc=len({source[0],source[-1]}-{target[0],target[-1]})
                        outside=set(map(point,f['ports']))==g['ports']
                        record=dict(source=sname,source_word=sw.hex(),target=tname,source_axis=f['axis'],
                                    target_axis=g['axis'],side=g['side'],source_run=f['change'],
                                    target_run=g['change'],axes=[v.bit_length()-1 for v in images],shift=shift,
                                    parent_edges=len(p)-1,gain=gain,arm=main,other_nonterminal=len(survivors),
                                    dropped=len(drop),moved_ports=pc,outside_ports_fixed=outside)
                        hits.append(record)
                        counts[(len(p)-1,gain,pc,len(drop),outside)]+=1
                        before=list(map(point,p))
                        off=lambda v:(v>>g['axis']&1)!=g['side']
                        far_before={v for v in before if off(v)}
                        far_after={v for v in q if off(v)}
                        for key in ['overall',f'gain-{gain}',f'gain-{gain}-moved-{pc}',
                                    f'gain-{gain}-dropped-{len(drop)}']:
                            rank=(int(outside),int(not drop),len(p),main,
                                  -len(drop),len(survivors),-len(far_before-far_after))
                            if key not in best or rank>best[key][0]:
                                verified(before,n);verified(q,n)
                                best[key]=(rank,dict(**record,before=before,after=q,old_return=source,
                                    new_return=target,lost_native=sorted(drop),added_native=sorted(add),
                                    lost_far=sorted(far_before-far_after),added_far=sorted(far_after-far_before)))
    return hits,counts,{k:v[1] for k,v in best.items()}


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('dimension',type=int)
    args=ap.parse_args()
    n=args.dimension
    source,target=inputs(n)
    hits,counts,best=matching(n,source,target)
    report=dict(dimension=n,source_edges=Counter(len(p)-1 for _,p in source.values()),
                target_shapes=len(target),qualified_placements=len(hits),
                source_shapes_attaining=len({r['source_word'] for r in hits}),
                counts=[dict(parent_edges=k[0],gain=k[1],moved_ports=k[2],original_sites_lost=k[3],
                             outside_ports_fixed=k[4],placements=c) for k,c in sorted(counts.items())],
                witnesses=best)
    (HERE/f'q{n}.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf8',newline='\n')
    (HERE/f'q{n}-placements.json.gz').write_bytes(gzip.compress(
        (json.dumps(hits,separators=(',',':'))+'\n').encode(),mtime=0))
    print(n,report['source_edges'],len(target),len(hits),report['source_shapes_attaining'],
          {k:(r['parent_edges'],r['gain'],r['dropped'],r['moved_ports'],r['arm']) for k,r in best.items()})


if __name__=='__main__':
    main()
