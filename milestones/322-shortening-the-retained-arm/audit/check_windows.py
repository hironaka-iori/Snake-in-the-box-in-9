"""Reconstruct the window formulas and check the dependencies in both exclusion ledgers."""
from functools import cache
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip
import json

HERE = Path(__file__).resolve().parent
M = HERE.parents[1]
W = HERE.parent / 'windows'
spec = spec_from_file_location('carlson_audit', M/'321-rejoining-a-severed-arm/carlson-audit.py')
previous = module_from_spec(spec)
spec.loader.exec_module(previous)
read = lambda p: json.loads(p.read_bytes())
N = [tuple(v^(1<<b) for b in range(9)) for v in range(512)]


def is_path(p):
    return len(set(p))==len(p) and all(((v^p[j]).bit_count()==1)==(i==j+1)
                                       for i,v in enumerate(p) for j in range(i))


def shape(p):
    codes=[]
    for v in (p,p[::-1]):
        seen={}
        word=[]
        for a,b in zip(v,v[1:]):
            word.append(seen.setdefault(a^b,len(seen)))
        codes.append(bytes(word))
    return min(codes)


@cache
def allfaces(d):
    result=[]
    for axes in combinations(range(9),d):
        offsets=tuple(sum(1<<b for j,b in enumerate(axes) if (i>>j)&1) for i in range(1<<d))
        for base in range(512):
            if base & offsets[-1]==0:
                result.append(tuple(base+x for x in offsets))
    return result


def cycle_cut(f, selected, fixed, cycle):
    ring=set(cycle)
    assert len(ring)==len(cycle) and ring and ring<=fixed|selected.keys()
    assert all(len(ring.intersection(N[v]))==2 for v in ring)
    f.clauses.append([-selected[v] for v in sorted(ring-fixed)])


def degree(f, x, tip, ns, previous_edges):
    g=previous.guarded_degree
    if tip is None:
        g(f,ns,2-previous_edges,2-previous_edges,[-x])
    else:
        f.clauses.append([-tip,x])
        g(f,ns,1-previous_edges,2-previous_edges,[-x])
        g(f,ns,0,1-previous_edges,[-tip])
        g(f,ns,2-previous_edges,len(ns),[-x,tip])


def direct_formula(core, q, cycles, bans, pins):
    f=previous.Formula()
    ends={core[0],core[-1]}
    fixed=set(core)-ends
    holes={v for v in range(512) if v not in core and fixed.isdisjoint(N[v]) and len(ends.intersection(N[v]))<2}
    reached=set(ends)
    stack=list(reached)
    while stack:
        v=stack.pop()
        nxt=holes.intersection(N[v])-reached
        stack.extend(nxt)
        reached.update(nxt)
    sites={v:f.variable() for v in sorted(reached)}
    for v in sorted(ends):
        f.clauses.append([sites[v]])
    for c in (0,1):
        joint=96+int(q==c)-sum(v.bit_count()%2==c for v in fixed)
        f.exactly([x for v,x in sites.items() if v.bit_count()%2==c],joint)
    tips={v:f.variable() for v in sites if v.bit_count()%2==q}
    for c in (0,1):
        f.exactly([x for v,x in tips.items() if v.bit_count()%2==c],2*int(q==c))
    for v,x in sites.items():
        degree(f,x,tips.get(v),[sites[w] for w in N[v] if w in sites],int(v in ends))
    for d,cap in ((2,3),(3,5)):
        for face in allfaces(d):
            limit=cap-sum(v in fixed for v in face)
            assert limit>=0
            lits=[sites[v] for v in face if v in sites]
            f.clauses.extend([-x for x in xs] for xs in combinations(lits,limit+1))
    for ring in cycles:
        cycle_cut(f,sites,fixed,ring)
    capacity=previous.capacity4()
    for face in allfaces(4):
        options=sum(1<<j for j,v in enumerate(face) if v in sites or v in fixed)
        cap=capacity[options]-sum(v in fixed for v in face)
        assert cap>=0
        lits=[sites[v] for v in face if v in sites]
        if cap>=len(lits):
            continue
        if comb(len(lits),cap+1)<=64:
            f.clauses.extend([-x for x in xs] for xs in combinations(lits,cap+1))
        else:
            f.at_most(lits,cap)
    for ban in bans:
        if all(v in sites for v in ban['extra']):
            f.clauses.append([-sites[v] for v in ban['extra']])
    for v,value in pins:
        if v in sites:
            f.clauses.append([sites[v] if value else -sites[v]])
        elif (v in fixed)!=value:
            f.clauses.append([])
    return f


def facet_formula(occupied,q,cycles,pins,connect=False):
    f=previous.Formula()
    fixed=set(occupied)
    degrees={v:len(fixed.intersection(N[v])) for v in fixed}
    assert all(d<=2 for d in degrees.values())
    far={v:f.variable() for v in range(256) if degrees.get(v,-1)!=2}
    isolated=0
    ends=[]
    for v in sorted(fixed):
        if degrees[v]==0:
            assert v.bit_count()%2==q
            f.clauses.append([far[v]])
            isolated+=1
        if degrees[v]==1:
            if v.bit_count()%2==q:
                ends.append(-far[v])
            else:
                f.clauses.append([far[v]])
    for c in (0,1):
        need=96+int(c==q)-sum(v.bit_count()%2==c for v in fixed)
        f.exactly([x for v,x in far.items() if (256+v).bit_count()%2==c],need)
    tip={v:f.variable() for v in far if (v+256).bit_count()%2==q}
    f.exactly([*tip.values(),*ends],2-isolated)
    for v,x in far.items():
        degree(f,x,tip.get(v),[far[w] for w in N[v][:8] if w in far],int(v in fixed))
    previous.face_constraints(f,far,fixed)
    if connect:
        # Every component must have a crossing because 193 exceeds the number
        # of occupied native sites. Only its degree-one vertices can cross.
        assert len(fixed)<193
        left=set(fixed)
        while left:
            component={min(left)}
            seen=set()
            while component!=seen:
                seen=component.copy()
                component|=set().union(*(set(N[v])&fixed for v in seen))
            left-=component
            if len(component)>1:
                end=sorted(v for v in component if degrees[v]==1)
                assert len(end)==2
                f.clauses.append([far[v] for v in end])
    for ring in cycles:
        cycle_cut(f,{256+v:x for v,x in far.items()},fixed,ring)
    for v,value in pins:
        if v in far:
            f.clauses.append([far[v] if value else -far[v]])
        elif value:
            f.clauses.append([])
    return f


def certificate(f,case,temp):
    digest=f.save(temp)
    assert digest==case['cnf_sha256'] and len(f.clauses)==case['clauses']
    file=W/'proofs'/case['proof']
    assert file.name==digest+'.lrat.gz'
    h=sha256()
    with gzip.open(file,'rb') as inp:
        for block in iter(lambda:inp.read(65536),b''):
            h.update(block)
    assert h.hexdigest()==case['raw_sha256']
    assert case['replay'].startswith(f'VERIFIED UNSAT variables={f.count} input_clauses={len(f.clauses)} ')
    return dict(formula=digest,proof=h.hexdigest(),variables=f.count,clauses=len(f.clauses))


def main(fresh=False):
    donors={r['donor_index']:r['path'] for r in read(M/'248-rooted-arm-capacity/parents.json')['rows']}
    catalogue={k:r['middle'] for k,r in read(M/'282-eight-dimensional-middle-in-the-full-cube/geometry.json').items()}
    catalogue['central91']=read(M/'284-unrestricted-93-edge-middle/decisions.json')['central-91']['core']
    catalogue.update({f'whole96-{d}':donors[d] for d in (30,49,59,69,73)})
    catalogue['Carlson98']=read(M/'321-rejoining-a-severed-arm/carlson-192.json')['donor']
    base=set(catalogue)
    direct=read(W/'decisions.json')
    windows=read(W/'facet-windows.json')
    masks=read(W/'facet-cases.json')
    catalogue.update({k:r['core'] for k,r in direct.items()})
    catalogue.update({'facet-'+k:r['core'] for k,r in windows.items()})
    graph={}
    location=HERE/'window-audit.json'
    audited=read(location)['certificates'] if not fresh and location.exists() else {}
    valid_digests=set()
    def evidence(case,generate):
        h=case['cnf_sha256']
        valid_digests.add(h)
        if h not in audited:
            audited[h]=certificate(generate(),case,file)
        assert audited[h]['formula']==h and audited[h]['proof']==case['raw_sha256']

    def match(core,hit):
        ref=catalogue[hit['known']]
        assert len(ref)==hit['vertices'] and 0<=hit['start']<=len(core)-len(ref)
        assert shape(ref)==shape(core[hit['start']:hit['start']+len(ref)])
        return hit['known']

    with TemporaryDirectory() as temp:
        file=Path(temp)/'independent.cnf'
        for k,r in direct.items():
            core=r['core']
            assert is_path(core) and core==donors[r['donor']][r['start']:r['start']+r['edges']+1]
            if 'transfer' in r:
                graph[k]={match(core,r['transfer'])}
            else:
                deps=set()
                for b in r['bans']:
                    assert is_path(b['path']) and shape(b['path'])==shape(catalogue[b['known']])
                    assert b['extra']==sorted(set(b['path'])-set(core))
                    deps.add(b['known'])
                for s,case in r['cases'].items():
                    assert case['parity']==int(s)
                    if case['status']=='excluded':
                        evidence(case,lambda:direct_formula(core,int(s),case['cycles'],r['bans'],case.get('pin',())))
                if all(r['cases'].get(str(i),{}).get('status')=='excluded' and
                       not r['cases'][str(i)].get('pin') for i in (0,1)):
                    graph[k]=deps
        for ident,r in masks.items():
            fixed=r['occupied']
            assert fixed==sorted(set(fixed)) and ident==sha256(bytes(fixed)).hexdigest()[:24]
            assert set(fixed)==set(r['run'])|set(r['other']) and is_path(r['run'])
            single=[v for v in fixed if all((v^w).bit_count()!=1 for w in fixed)]
            for s,case in r['cases'].items():
                q=int(s)
                assert case['parity']==q
                if case['status']=='parity':
                    assert len(single)>2 or any(v.bit_count()%2!=q for v in single)
                if case['status']=='excluded':
                    evidence(case,lambda:facet_formula(fixed,q,case['cycles'],case.get('pins',()),
                                                        case.get('native_components_cross',False)))
        from chamber_cover import coverage
        for key,r in windows.items():
            d,k,m=map(int,key.split('-'))
            core=r['core']
            assert core==donors[d][k:k+m+1] and is_path(core)
            if 'transfer' in r:
                graph['facet-'+key]={match(core,r['transfer'])}
            else:
                deps=coverage(r,catalogue,masks,shape,match)
                if r['complete']:
                    graph['facet-'+key]=deps
    proved=set(base)
    while True:
        enlarged=proved|{k for k,requires in graph.items() if requires<=proved}
        if enlarged==proved:
            break
        proved=enlarged
    assert proved==base|graph.keys(),set(graph)-proved
    output=dict(independent_direct=sorted(graph.keys()&direct.keys()),independent_facet=sorted(k[6:] for k in graph if k.startswith('facet-')),
                dependencies={k:sorted(v) for k,v in graph.items()},certificates={h:audited[h] for h in sorted(valid_digests)},
                scope='Independent variable and clause reconstruction, proof digest and original replay receipt. Shared totaliser and DIMACS writer. The native proof replay was performed by the primary computation.')
    location.write_text(json.dumps(output,separators=(',',':'))+'\n')
    print(len(output['independent_direct']),'direct;',len(output['independent_facet']),'facet;',len(valid_digests),'certificates')


if __name__=='__main__':
    import sys
    main('--fresh' in sys.argv)
