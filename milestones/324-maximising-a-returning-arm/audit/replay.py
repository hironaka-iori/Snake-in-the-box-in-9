"""Reconstruct the four native occupancies and audit threshold and explicit path receipts."""
from collections import Counter
import gzip
from hashlib import sha256
from itertools import groupby
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]
sys.path.insert(0,str(M/'323-return-at-91/audit'))
from native_sets import N, native_key, ordered_components, read, subsets


def occupancy(core):
    body=set(core)
    optional={v for v in range(256) if v not in body and not N[v]&set(core[1:-1])
              and len(N[v]&{core[0],core[-1]})<=1}
    cases={}
    for extra in subsets(optional):
        occupied=body|extra
        parts=ordered_components(occupied)
        if not parts:
            continue
        main,=[p for p in parts if core[0] in p]
        other=[p for p in parts if p!=main]
        for r in other:
            if len(r)<3:
                continue
            tips={v for p in parts for v in (p[0],p[-1])}
            for ports in subsets(tips):
                if not {r[0],r[-1]}<=ports or any(not ports.intersection(p) for p in parts):
                    continue
                if any(N[v]&ports for v in ports):
                    continue
                if sum(len(N[v]&occupied)+(v in ports)==1 for v in occupied)>2:
                    continue
                a,s,c=native_key(main,occupied-set(main),ports)
                h=sha256(bytes(sorted(a+s))).hexdigest()[:24]
                row=cases.setdefault(h,dict(run=list(a),other=list(s),ports=set()))
                row['ports'].add(c)
    return optional,cases


def induced(p,dim):
    assert all(0<=v<1<<dim for v in p) and len(p)==len(set(p))
    positions={v:i for i,v in enumerate(p)}
    for v,i in positions.items():
        neighbours={positions[v^(1<<b)] for b in range(dim) if v^(1<<b) in positions}
        assert neighbours=={j for j in (i-1,i+1) if 0<=j<len(p)}


def analyse(p):
    induced(p,9)
    runs=[list(g) for _,g in groupby(p,key=lambda v:v//256)]
    low=[r for r in runs if r[0]<256]
    a=max(low,key=len)
    native={v for v in p if v<256}
    ports={v for v in native if v+256 in p}
    returned=[r for r in low if r!=a and {r[0],r[-1]}<=ports and len(r)>=3]
    assert returned
    canon,rest,cross=native_key(a,native-set(a),ports)
    mask=sha256(bytes(sorted(canon+rest))).hexdigest()[:24]
    return dict(edges=len(p)-1,mask=mask,canonical_ports=cross,crossings=len(ports),
                native_run_edges=sorted((len(r)-1 for r in low),reverse=True),
                facet_runs=[len(r)-1 for r in runs],
                colours=[sum(v.bit_count()%2==c for v in p) for c in (0,1)])


def minimum_counts(minimum,majority):
    return [((minimum+1)//2)+int(minimum%2==0 and c==majority) for c in (0,1)]


def main():
    donor,=[r['path'] for r in read(M/'248-rooted-arm-capacity/parents.json')['rows'] if r['donor_index']==59]
    optional,masks=occupancy(donor[5:97])
    catalogue=read(HERE.parent/'native-59-5-91.json')
    assert {h:{k:v for k,v in r.items() if k!='ports'} for h,r in masks.items()}==catalogue
    for r in masks.values():
        r['ports']=sorted(r['ports'])
    constructions={}
    for path in sorted((M/'323-return-at-91/construct').glob('construction-*.json')):
        witness=read(path)
        p=witness['vertices']
        r=analyse(p)
        i,e=witness['offset'],witness['retained']
        core=donor[i:i+e+1]
        assert any(p[j:j+e+1] in (core,core[::-1]) for j in range(len(p)-e))
        assert r['edges']==witness['edges'] and r['facet_runs']==witness['facet_runs']
        if (i,e)==(5,91):
            assert r['mask'] in masks and r['canonical_ports'] in masks[r['mask']]['ports']
        r.update(retained=e,offset=i,canonical_path_sha256=sha256(
            json.dumps(min(p,p[::-1]),separators=(',',':')).encode()).hexdigest())
        constructions[path.name]=r
    ledger=read(HERE.parent/'thresholds.json')
    decisions={}
    for h,rows in ledger.items():
        assert h in masks
        for key,row in rows.items():
            minimum,q=map(int,key.split('-'))
            assert minimum==row['minimum'] and q==row['majority']
            out=dict(status=row['status'],minimum=minimum,majority=q)
            if row['status']=='witness':
                p=row['vertices']
                r=analyse(p)
                assert {v for v in p if v<256}==set(catalogue[h]['run']+catalogue[h]['other'])
                assert all(n>=lower for n,lower in zip(r['colours'],minimum_counts(minimum,q)))
                assert r['mask']==h and r['edges']==row['edges'] and r['edges']>=minimum
                out.update(r)
            elif row['status']=='excluded':
                evidence=HERE.parent/'proofs'/row['proof']
                assert row['proof']==row['cnf_sha256']+'.lrat.gz'
                with gzip.open(evidence,'rb') as source:
                    digest=sha256()
                    for block in iter(lambda: source.read(262144),b''):
                        digest.update(block)
                assert digest.hexdigest()==row['raw_sha256'] and row['replay'].startswith('VERIFIED UNSAT ')
                out.update(proof=row['proof'],raw_sha256=digest.hexdigest())
            decisions[h+'-'+key]=out
    ranges={}
    for h in masks:
        bounds=ledger.get(h,{})
        targets=sorted({v['minimum'] for v in bounds.values()})
        upper=[x-1 for x in targets if all(bounds.get(f'{x}-{q}',{}).get('status')=='excluded'
               for q in (range(2) if x%2==0 else [0]))]
        lower=[r['edges'] for r in [*constructions.values(),*decisions.values()] if r.get('mask')==h]
        ranges[h]=dict(witness_lower=max(lower,default=None),direct_upper=min(upper,default=None))
    out=dict(native_sites_available=sorted(optional),native_subsets=2**len(optional),masks=masks,
             constructions=constructions,decisions=decisions,direct_ranges=ranges)
    (HERE/'threshold-evidence.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8',newline='\n')
    print('native',len(masks),'ranges',ranges,'decisions',Counter(r['status'] for r in decisions.values()))


if __name__=='__main__':
    main()
