"""Reconstruct the length decisions with one prescribed returning three-vertex run."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
from check_windows import HERE, W, N, read, previous, degree, cycle_cut, certificate, is_path


def encode(core,triple,target,colour,cycles):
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
    return f


def main():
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
            if case['status']=='excluded':
                count=case['initial_cycles']
                rings=report['initial_bridge_cycles'][str(idx)] if count else []
                assert len(rings)==count
                f=encode(run,triple,target,q,rings+case['cycles'])
                res[key]=dict(status='excluded',certificate=certificate(f,case,Path(tmp)/'return.cnf'))
            elif case['status']=='witness':
                p=case['path']
                assert len(p)==target+1 and all(0<=v<512 for v in p) and is_path(p)
                assert {v for v in p if v<256}==set(run+triple)
                assert any(p[i:i+len(run)] in (run,run[::-1]) for i in range(len(p)-len(run)+1))
                snippet=[256+triple[0],*triple,256+triple[-1]]
                assert any(p[i:i+5] in (snippet,snippet[::-1]) for i in range(len(p)-4))
                res[key]=dict(status='verified witness',edges=target)
            else:
                assert case['status']=='open'
                res[key]=dict(status='open')
    (HERE/'first-return-audit.json').write_text(json.dumps(res,separators=(',',':'))+'\n')
    print([(k,r['status']) for k,r in res.items()])


if __name__=='__main__':
    main()
