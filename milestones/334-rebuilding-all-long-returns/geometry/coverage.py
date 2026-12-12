"""Audit a snapshot of the grouped decisions without reading large proofs or DIMACS files."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from itertools import combinations,groupby
from pathlib import Path
import gzip
import json
import re
import sys
from coverage_formulas import ADJ,dimensions

HERE=Path(__file__).resolve().parent
ROUND=HERE.parent
M=ROUND.parent
R329=M/'329-moving-a-return-port'
R331=M/'331-rebuilding-the-longer-return'
R332=M/'332-escaping-the-native-exchange-component'/'target'
R333=M/'333-releasing-a-second-connector'

def read(p):
    raw=p.read_bytes()
    return json.loads(gzip.decompress(raw) if p.suffix=='.gz' else raw)

def opposite_domain(support,pairs):
    forced=set(pairs[2]+pairs[3])
    optional=set(pairs[0]+pairs[1])
    assert all(not forced.intersection(ADJ[v]) for v in forced)
    interior=support-optional-forced
    allowed=set()
    for v in range(256):
        touches=forced.intersection(ADJ[v])
        if v in interior or len(touches)+int(v in optional)>2:
            continue
        if any(touches.issuperset(pair) for pair in pairs[2:]):
            continue
        allowed.add(v)
    return allowed

def reconstruct():
    arms=read(R331/'census.json')['fixed']
    short,=read(R331/'maximum-18.json.gz')
    longer=read(R331/'maximum-59.json.gz')
    assert 42 not in set().union(*arms)
    assert arms[0][0]==34 and 42 in ADJ[34]
    arms=[[42,*arms[0]],arms[1]]
    assert [len(p) for p in arms+[short]]==[14,36,14]
    assert [(p[0],p[-1]) for p in arms+[short]]==[(42,36),(201,133),(161,178)]
    atlas=read(R329/'geometry/iterations/records-any.json.gz')
    old=[frozenset(atlas['root_native_runs']['2'])]
    for record in atlas['states'][1:]:
        anc=old[record['parent']]
        if record['run_index']==2:
            assert record['removed'] in anc and record['added'] not in anc
            anc=anc-{record['removed']}|{record['added']}
        old.append(anc)
    bank=set(old)
    assert len(bank)==348
    masks={frozenset(q) for q in longer}
    assert len(masks)==len(longer)==858 and bank<=masks
    census=read(R331/'audit/census-59.json')
    assert (census['maximum_edges'],census['undirected_maximisers'])==(35,858)
    census=read(R331/'audit/census-18.json')
    assert (census['maximum_edges'],census['undirected_maximisers'])==(13,1)
    result=[]
    for i,long in enumerate(longer):
        parts=arms+[short,long]
        support=set().union(*parts)
        assert len(long)==36 and len(support)==100 and 193 not in support
        assert all(sum(v.bit_count()%2==q for v in support)==50 for q in (0,1))
        for p in parts:
            for j,v in enumerate(p):
                assert support.intersection(ADJ[v])==set(p[max(j-1,0):j])|set(p[j+1:j+2])
        pairs=tuple(tuple(sorted((p[0],p[-1]))) for p in parts)
        result.append(dict(index=i,native=support,old=frozenset(long) in bank,
                           far=opposite_domain(support,pairs),pairs=pairs))
    # Compare the independently obtained literal domains to the actual formula
    # builder for every ID; neither a CNF nor a proof is instantiated here.
    sys.path.insert(0,str(R332))
    from model import admissible_far,catalogue
    for independent,actual in zip(result,catalogue(list(range(858)),[42]),strict=True):
        assert independent['index']==actual['id']
        assert independent['native']==actual['native'] and independent['pairs']==actual['pairs']
        assert independent['far']==admissible_far(actual)
    return result,longer

def witness(population):
    pfile=R332.parent/'archive'/'witness-191-5f011d52cdb6.json'
    item=read(pfile)
    w=item['vertices']
    assert len(w)==len(set(w))==192 and all(0<=v<512 for v in w)
    assert {frozenset((v,u)) for v,u in combinations(w,2) if (v^u).bit_count()==1}=={
        frozenset((v,u)) for v,u in zip(w,w[1:])}
    r=population[item['long']]
    assert {v for v in w if v<256}==r['native']
    runs=[list(g) for _,g in groupby(w,lambda v:v>>8)]
    returned={tuple(sorted((s[0],s[-1]))) for s in runs[1:-1] if s[0]<256}
    assert set(r['pairs'][2:])<=returned
    return dict(file=pfile.name,long_index=item['long'],vertices=192,edges=191,verified_pairs=18336)

def certificate(record,folder,packed):
    h=record['cnf_sha256']
    assert re.fullmatch('[0-9a-f]{64}',h) and re.fullmatch('[0-9a-f]{64}',record['raw_sha256'])
    assert record['proof']==h+'.lrat.gz'
    fields=dict((k,int(v)) for k,v in re.findall(r'(\w+)=(\d+)',record['replay']))
    assert record['replay'].startswith('VERIFIED UNSAT ') and fields['empty_id']>record['clauses']
    assert (fields['variables'],fields['input_clauses'])==(record['variables'],record['clauses'])
    p=folder/'proofs'/record['proof']
    raw_ok=p.is_file() and p.stat().st_size==record['compressed_bytes']
    compact_ok=False
    if record['proof'] in packed:
        compact=packed[record['proof']]
        q=folder/'certificates'/compact['file']
        assert compact['file']==h+'.drup.xz' and q.is_file() and q.stat().st_size==compact['bytes']
        assert compact['additions']==fields['additions'] and 's VERIFIED' in compact['receipt']
        compact_ok=True
    assert raw_ok or compact_ok,(folder,record['proof'])
    return dict(raw_present=raw_ok,compact_checked=compact_ok)

def base_case(r):
    return (r['status']=='excluded' and r['minimum']<=192 and r['extensions']==[42]
            and r['maximum_archive_far_omissions'] is None and not r.get('square_residual',False)
            and r.get('connector') is None)

def inheritance(population,paths):
    prior=read(R332/'results.json')
    middle=read(R333/'results.json')
    r378,=[r for r in prior if base_case(r) and r['ids']==[378] and r['minimum']==188]
    r383,=[r for r in prior if base_case(r) and r['ids']==[383] and r['minimum']==192]
    twins,=[r for r in middle if base_case(r) and r['ids']==[563,565] and r['minimum']==188
             and not r.get('required') and not r.get('retained_connector')]
    pinned,=[r for r in middle if base_case(r) and r['ids']==[408] and r['minimum']==188
              and r.get('required')==[257] and r.get('retained_connector')==[257]]
    # Verify the entire ordered transfer, its adjacency at the changed corner and
    # the tips whose four opposite crossing sites must remain in the snake.
    p,q=paths[408],paths[378]
    assert [(k,v,w) for k,(v,w) in enumerate(zip(p,q)) if v!=w]==[(12,64,1)]
    assert p[11:14]==[0,64,65] and q[11:14]==[0,1,65]
    assert population[408]['pairs']==population[378]['pairs']
    cases=[]
    for r,folder,pins in ((r378,R332,[]),(r383,R332,[]),(twins,R333,[]),(pinned,R333,[257])):
        dimensions([population[i] for i in r['ids']],r['minimum'],r,len(pins))
        status=certificate(r,folder,{})
        cases.append(dict(ids=r['ids'],minimum=r['minimum'],opposite_pins=pins,cnf_sha256=r['cnf_sha256'],**status))
    return cases

def main():
    ap=ArgumentParser()
    ap.add_argument('--complete',action='store_true',help='Require all 858 native placements to be covered')
    args=ap.parse_args()
    population,paths=reconstruct()
    earlier=inheritance(population,paths)
    old={r['index'] for r in population if r['old']}
    all_ids=set(range(len(population)))
    common={378,383,408,563,565}
    assert not common&old
    raw=(ROUND/'decisions.json').read_bytes()
    records=json.loads(raw)
    packed=read(ROUND/'compact.json') if (ROUND/'compact.json').exists() else {}
    covered=set()
    audits=[]
    ignored=Counter()
    for r in records:
        if r['status']!='excluded':
            ignored[r['status']]+=1
            continue
        # This ledger is a family of unpinned free-opposite decisions under the
        # same native extensions. An unexpected restriction needs separate review.
        assert base_case(r) and not r.get('required') and not r.get('retained_connector')
        ids=r['ids']
        assert ids and len(set(ids))==len(ids) and set(ids)<=all_ids
        subset=[population[i] for i in ids]
        nv,nc=dimensions(subset,r['minimum'],r)
        status=certificate(r,ROUND,packed)
        covered.update(ids)
        audits.append(dict(ids=ids,minimum=r['minimum'],cnf_sha256=r['cnf_sha256'],
                           variables=nv,clauses=nc,**status))
    missing=sorted(all_ids-(covered|common))
    if args.complete:
        assert not missing,missing
    report=dict(decision_ledger_sha256=sha256(raw).hexdigest(),native_vertices=100,native_parities=[50,50],
                attaining_witness=witness(population),
                needed_opposite_vertices=93,independently_reconstructed_dimensions=len(audits),
                earlier_cases=earlier,earlier_five=sorted(common),
                current_outside_covered=len(covered-old),current_old_covered=len(covered&old),
                total_covered=len(covered|common),total_missing=len(missing),missing=missing,
                local_raw_refutations=sum(r['raw_present'] for r in audits),
                compact_refutations_with_replay_receipts=sum(r['compact_checked'] for r in audits),
                ignored_status_counts=ignored,cases=audits)
    (HERE/'coverage.json').write_text(json.dumps(report,separators=(',',':'))+'\n')
    print({k:report[k] for k in ('total_covered','current_outside_covered','current_old_covered',
          'total_missing','independently_reconstructed_dimensions','compact_refutations_with_replay_receipts')})

if __name__=='__main__':
    main()
