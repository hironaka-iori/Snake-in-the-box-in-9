"""Reconstruct each occupied-facet catalogue and verify the proof dependencies."""
from collections import Counter,defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import gzip
from windows import HERE,M,DONORS,OLD,read,save,shape


def adjacent(x,y):
    return (x^y).bit_count()==1


def graphs(sites):
    adj={v:[u for b in range(8) if (u:=v^(1<<b)) in sites] for v in sites}
    if any(len(a)>2 for a in adj.values()):
        return None
    left=set(sites)
    components=[]
    for start,ns in adj.items():
        if start not in left or len(ns)==2:
            continue
        path=[start]
        left.remove(start)
        for v in path:
            more=[w for w in adj[v] if w in left]
            if more:
                w,=more
                left.remove(w)
                path.append(w)
        components.append(path)
    return None if left else components


def ident(path,extra):
    options=[]
    for p in (path,path[::-1]):
        bits={}
        codes=[0]
        for x,y in zip(p,p[1:]):
            bit=x^y
            if bit not in bits:
                bits[bit]=1<<len(bits)
            codes.append(codes[-1]^bits[bit])
        assert len(bits)==8
        others=sorted(sum(new for old,new in bits.items() if (v^p[0])&old) for v in extra)
        options.append((codes,others))
    run,others=min(options)
    return sha256(bytes(sorted(run+others))).hexdigest()[:24]


def contains(path,small):
    if len(small)>len(path):
        return False
    word=shape(small)
    return any(shape(path[i:i+len(small)])==word for i in range(len(path)-len(small)+1))


def literal(q):
    assert len(q)==len(set(q)) and all(0<=v<512 for v in q)
    assert all(adjacent(v,w)==(j==i+1) for j,w in enumerate(q) for i,v in enumerate(q[:j]))


def check_sets(core,row,lookup):
    body=set(core)
    possible=[x for x in range(256) if x not in body and
              all(not adjacent(x,v) for v in core[1:-1]) and
              not (adjacent(x,core[0]) and adjacent(x,core[-1]))]
    expected=set()
    for size in range(len(possible)+1):
        for selected in combinations(possible,size):
            sites=body|set(selected)
            pieces=graphs(sites)
            if pieces is None:
                continue
            run,=[p for p in pieces if core[0] in p]
            assert contains(run,core)
            transfer=row['inherited_runs'].get(shape(run).hex())
            if transfer:
                assert contains(run,lookup[transfer['known']])
                continue
            singleton=[p[0] for p in pieces if len(p)==1]
            if len(singleton)>2 or len({v.bit_count()%2 for v in singleton})>1:
                continue
            expected.add(ident(run,sites-set(run)))
    assert expected==set(row['occupancies'])
    return len(possible)


def main():
    direct=read(HERE/'decisions.json') if (HERE/'decisions.json').exists() else {}
    rows=read(HERE/'facet-windows.json') if (HERE/'facet-windows.json').exists() else {}
    states=read(HERE/'facet-cases.json') if (HERE/'facet-cases.json').exists() else {}
    lookup=dict(OLD)
    lookup.update({key:row['core'] for key,row in direct.items()})
    lookup.update({'facet-'+key:row['core'] for key,row in rows.items()})
    proven=set(OLD)
    dependencies={}
    for k,r in direct.items():
        if r.get('transfer'):
            parent=r['transfer']['known']
            assert contains(r['core'],lookup[parent])
            dependencies[k]={parent}
        else:
            for ban in r['bans']:
                literal(ban['path'])
                assert shape(ban['path'])==shape(lookup[ban['known']])
                assert set(ban['extra'])==set(ban['path'])-set(r['core'])
            if all(r['cases'].get(str(q),{}).get('status')=='excluded' for q in (0,1)):
                dependencies[k]={b['known'] for b in r['bans']}
    for k,r in rows.items():
        if not r['complete']:
            continue
        if r.get('transfer'):
            target=r['transfer']['known']
            assert contains(r['core'],lookup[target])
            dependencies['facet-'+k]={target}
        else:
            for name in r['occupancies']:
                s=states[name]
                assert all(s['cases'][str(p)]['status'] in ('parity','excluded','partitioned') for p in (0,1))
            dependencies['facet-'+k]={v['known'] for v in r['inherited_runs'].values()}
    while new:={k for k,dep in dependencies.items() if k not in proven and dep<=proven}:
        proven.update(new)
    assert set(dependencies)<=proven
    checked_masks={k:check_sets(r['core'],r,lookup) for k,r in rows.items() if 'occupancies' in r}
    witnesses=read(M.parent/'work/bank9.json')
    archive=read(M/'321-rejoining-a-severed-arm/successful-96-audit.json')
    exact=defaultdict(list)
    attain={}
    catalogue=defaultdict(dict)
    for k in sorted(proven):
        p=lookup[k]
        catalogue[len(p)].setdefault(shape(p),k)
    for i,p in DONORS.items():
        ref=archive[str(i)]['attaining_bank_id']
        path=witnesses[ref]['vertex_sequence']
        literal(path)
        assert len(path)==192 and contains(path,p)
        matching=[j for j in range(len(path)-len(p)+1) if shape(path[j:j+len(p)])==shape(p)]
        assert matching
        attain[i]=dict(bank_id=ref,full_96_starts=matching,vertices=len(path))
        occurrences=[]
        for length,words in catalogue.items():
            for j in range(len(p)-length+1):
                word=shape(p[j:j+length])
                if word in words:
                    occurrences.append((length,j,words[word]))
        shortest=min(catalogue)-1
        for n in range(shortest,97):
            certified=[]
            for j in range(len(p)-n):
                candidates=[(length,k) for length,start,k in occurrences if j<=start and start+length<=j+n+1]
                if candidates:
                    certified.append(dict(start=j,certificate=min(candidates)[1]))
            if certified:
                exact[str(n)].append(dict(donor=i,windows=certified))
    witness_counts={key:sum(len(r['windows']) for r in values) for key,values in exact.items()}
    report=dict(attaining_191_records=attain,native_masks_independently_reconstructed=checked_masks,
                proven_cores=len(proven)-len(OLD),proven_per_length=witness_counts,windows=exact,
                distinct_window_shapes={str(n):len({shape(p[i:i+n+1]) for p in DONORS.values()
                    for i in range(len(p)-n)}) for n in range(90,97)},
                verified_192_exclusion_dependencies={k:sorted(v) for k,v in sorted(dependencies.items())})
    save(HERE/'coverage.json',report)
    print('Exact 191-edge containment counts by window length:',witness_counts,flush=True)

if __name__=='__main__':
    main()
