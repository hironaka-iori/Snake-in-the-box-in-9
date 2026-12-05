"""Reconstruct the length decisions with one prescribed returning three-vertex run."""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import json
from check_windows import HERE, W, N, read, previous, degree, cycle_cut, certificate, is_path


def encode(core,triple,target,colour,cycles,minimal=False):
    native=set(core+triple)
    main={core[0],core[-1]}
    returned={triple[0],triple[-1]}
    ports=main|returned
    f=previous.Formula()
    far={v:f.variable() for v in range(256) if v not in native-ports}
    for v in sorted(returned):
        f.clauses.append([far[v]])
    f.clauses.append([far[v] for v in sorted(main)])
    ends={v:f.variable() for v in far if target%2 or (v+256).bit_count()%2==colour}
    for q in (0,1):
        count=(target+1)//2+int(target%2==0 and q==colour)-sum(x.bit_count()%2==q for x in native)
        f.exactly([x for v,x in far.items() if (v+256).bit_count()%2==q],count)
        possible=[v for v in sorted(main) if v.bit_count()%2==q]
        if target%2==0 and colour!=q:
            f.clauses.extend([[far[v]] for v in possible])
        else:
            f.exactly([x for v,x in ends.items() if (v+256).bit_count()%2==q]+[-far[v] for v in possible],
                      1 if target%2 else 2)
    for v,x in far.items():
        degree(f,x,ends.get(v),[far[u] for u in N[v][:8] if u in far],int(v in ports))
    previous.face_constraints(f,far,native)
    lifted={256+v:x for v,x in far.items()}
    for cycle in cycles:
        cycle_cut(f,lifted,native,cycle)
    if minimal:
        f.clauses.append([-far[core[0]],-far[core[-1]]])
        selector=f.variable()
        for end,guard in ((triple[0],selector),(triple[-1],-selector)):
            for v in N[end][:8]:
                if v in far:
                    f.clauses.append([guard,-far[v]])
    return f


def verify(case,run,triple,rings,output):
    target,q=case['target'],case['majority']
    if case['status']=='excluded':
        assert len(rings)==case['initial_cycles']
        f=encode(run,triple,target,q,rings+case['cycles'],case.get('minimal_span',False))
        return dict(status='excluded',certificate=certificate(f,case,output))
    if case['status']=='witness':
        p=case['path']
        assert len(p)==target+1 and all(0<=v<512 for v in p) and is_path(p)
        assert {v for v in p if v<256}==set(run+triple)
        assert any(p[i:i+len(run)] in (run,run[::-1]) for i in range(len(p)-len(run)+1))
        seq=[256+triple[0],*triple,256+triple[-1]]
        assert any(p[i:i+len(seq)] in (seq,seq[::-1]) for i in range(len(p)-len(seq)+1))
        if case.get('minimal_span'):
            assert sum(v+256 in p for v in (run[0],run[-1]))==1
            assert p[0] in (triple[0]+256,triple[-1]+256) or p[-1] in (triple[0]+256,triple[-1]+256)
        return dict(status='verified witness',edges=target)
    assert case['status']=='open'
    return dict(status='open')


def first():
    report=read(W/'genuine-return.json')
    native=read(HERE/'native-return-families.json')['rows']['30-0-92']['groups']
    assert len(native)==1 and report['runs']==[native[0]['run']]
    triple=report['returned_run']
    assert len(triple)==3 and is_path(triple)
    assert {tuple(c['other']) for c in native[0]['charts']}=={tuple(sorted(triple))}
    res={}
    with TemporaryDirectory() as tmp:
        for key,case in report['cases'].items():
            target,idx,q=map(int,key.split('-'))
            run=report['runs'][idx]
            assert case['target']==target and case['majority']==q
            rings=report['initial_bridge_cycles'][str(idx)] if case['initial_cycles'] else []
            res[key]=verify(case,run,triple,rings,Path(tmp)/'return.cnf')
    (HERE/'first-return-audit.json').write_text(json.dumps(res,separators=(',',':'))+'\n')
    print([(k,r['status']) for k,r in res.items()])
    return report,res


def census(report,prior):
    from native_return_families import chart_key
    valid=read(HERE/'native-return-families.json')
    geometries={}
    for ref in valid['summary']['92']['after_transfer']:
        for group in valid['rows'][ref]['groups']:
            if group['inherited'] is not None:
                continue
            for chart in group['charts']:
                # The mark of the long component fixes its order up to reversal.
                sites=chart_key(dict(run=chart['run'],other=chart['other'],ports=[]))
                r,x,_=sites
                h=sha256(bytes(sorted(r+x))).hexdigest()[:24]
                geometries.setdefault(h,set()).add(ref)
    assert len(geometries)==15
    out={}
    with TemporaryDirectory() as tmp:
        for file in sorted(W.glob('return-census*.json')):
            cases=read(file)
            target=int(file.stem.split('-')[-1]) if file.stem!='return-census' else 192
            layer={}
            for key,row in cases.items():
                assert set(row['representatives'])==geometries[key]
                run,triple=row['run'],row['returned']
                assert is_path(triple) and len(triple) in (3,4)
                rr,xx,_=chart_key(dict(run=run,other=triple,ports=[]))
                assert sorted(rr+xx)==row['canonical']
                layer[key]={}
                for col,d in row['cases'].items():
                    if d['status']=='transfer':
                        assert run==report['runs'][0] and report['returned_run'] in (triple,triple[::-1])
                        assert d['source']==f'{target}-0-{col}'
                        layer[key][col]=dict(status='transfer',prior=prior[d['source']]['status'])
                    else:
                        assert d['target']==target and d['majority']==int(col)
                        rings=row['initial_bridge_cycles'] if d['initial_cycles'] else []
                        layer[key][col]=verify(d,run,triple,rings,Path(tmp)/'return.cnf')
            out[file.stem]=layer
    if out:
        (HERE/'return-census-audit.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    if (W/'minimal-spans.json').exists():
        spans=read(W/'minimal-spans.json')
        extra={}
        with TemporaryDirectory() as tmp:
            for key,row in spans.items():
                assert set(row['representatives'])==geometries[key]
                run,ret=row['run'],row['returned']
                extra[key]={}
                for text,case in row['cases'].items():
                    m=int(text)
                    assert case['minimal_span'] and case['target']==92+len(ret)-1+3+m
                    assert case['target']>=193 and m<=98
                    p=run[0].bit_count()%2
                    assert any(((p+v.bit_count())%2)==m%2 for v in (ret[0],ret[-1]))
                    rings=row['initial_bridge_cycles'] if case['initial_cycles'] else []
                    extra[key][text]=verify(case,run,ret,rings,Path(tmp)/'span.cnf')
        (HERE/'minimal-span-audit.json').write_text(json.dumps(extra,separators=(',',':'))+'\n')
        summary={}
        census192=read(W/'return-census.json')
        for key in geometries:
            mask=census192[key]
            run,ret=mask['run'],mask['returned']
            r=len(ret)-1
            p=run[0].bit_count()%2
            required=[j for j in range(95,99) if 92+r+3+j>192 and
                      any((w.bit_count()+p)%2==j%2 for w in (ret[0],ret[-1]))]
            verified=[j for j in required if extra.get(key,{}).get(str(j),{}).get('status')=='excluded']
            b=out['return-census'][key]
            base=all(x.get('status')=='excluded' or x.get('status')=='transfer' and x.get('prior')=='excluded'
                     for x in b.values()) and len(b)==2
            summary[key]=dict(required=required,verified=verified,excludes_all_longer=base and verified==required)
        (HERE/'minimal-span-summary.json').write_text(json.dumps(summary,separators=(',',':'))+'\n')


if __name__=='__main__':
    report,prior=first() if (W/'genuine-return.json').exists() else ({},{})
    census(report,prior)
