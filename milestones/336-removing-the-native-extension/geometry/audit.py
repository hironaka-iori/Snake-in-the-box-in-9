"""Audit the 968 placements without the native extension and their square-transfer dependencies."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from itertools import groupby
from pathlib import Path
import json
import runpy
import sys
from inherited import inheritance as unextended_bare

HERE=Path(__file__).resolve().parent
ROUND=HERE.parent
R334=ROUND.parent/'334-rebuilding-all-long-returns'
sys.path.insert(0,str(R334/'geometry'))
from coverage import R332,base_case,certificate,inheritance,read,reconstruct,witness
from coverage_extra import generate
from coverage_formulas import ADJ,degree_clauses,dimensions

endpoint_audit=runpy.run_path(str(R334/'geometry/end-audit.py'))
extend_core=endpoint_audit['extend_core']


def classification():
    catalogue=generate()
    assert catalogue==read(R334/'geometry/extra.json')
    by_42={}
    for s in catalogue['states']:
        choices=by_42.setdefault(s['site_42'],{})
        ext=(193,) if s['site_193'] else ()
        choices[ext,()]={i for r in s['maximal_free_site_sets'] for i in r['long_indices']}
        for group in s['endpoint_decision_groups']:
            ends=tuple(group['native_singletons'])
            choices[ext,ends]=set(group['long_indices'])
    expected=by_42[False]
    assert expected==by_42[True]
    assert len(expected[(),()])==858 and len(expected[(193,),()])==24
    assert sum(len(ids) for (_,ends),ids in expected.items() if ends)==86
    return expected


def checked_dependencies(population, paths, expected):
    """Match every 42-present configuration to its published coverage audit and current proof receipt."""
    geo=R334/'geometry'
    bare=read(geo/'coverage.json')
    detached=read(geo/'end-audit.json')
    packed=read(R334/'compact.json')
    coverage={key:set() for key in expected}
    older=inheritance(population,paths)
    coverage[(),()].update(i for r in older for i in r['ids'])
    assert sorted(coverage[(),()])==bare['earlier_five']
    prior193=endpoint_audit['inherited_bare'](population,expected[(193,),()])
    coverage[(193,),()].update(i for r in prior193 for i in r['ids'])
    receipts={}
    for name,audit,field in (('decisions.json',bare,'decision_ledger_sha256'),
                             ('endpoints.json',detached,'endpoint_ledger_sha256')):
        raw=(R334/name).read_bytes()
        assert sha256(raw).hexdigest()==audit[field]
        by_digest={r['cnf_sha256']:r for r in audit['cases']}
        assert set(by_digest)=={r['cnf_sha256'] for r in json.loads(raw) if r['status']=='excluded'}
        for r in json.loads(raw):
            if r['status']!='excluded':
                continue
            assert r['extensions'] in ([42],[42,193]) and not r.get('square_residual')
            assert r['maximum_archive_far_omissions'] is None
            assert not any(r.get(k) for k in ('required','retained_connector','connector'))
            ext=tuple(x for x in r['extensions'] if x!=42)
            ends=tuple(r.get('native_endpoints',[]))
            listed=by_digest[r['cnf_sha256']]
            assert listed['ids']==r['ids'] and listed['minimum']==r['minimum']
            assert listed['variables']==r['variables'] and listed['clauses']==r['clauses']
            if ends:
                assert name=='endpoints.json' and listed['detached']==list(ends)
                assert listed['extensions']==r['extensions'] and r['minimum']==192-len(ends)
            else:
                assert name=='decisions.json' and base_case(r)
            certificate(r,R334,packed)
            coverage[ext,ends].update(r['ids'])
        receipts[name]=audit[field]
    assert coverage==expected
    return receipts,{i:r['cnf_sha256'] for r in prior193 for i in r['ids']}


def inherited_no42(population, compatible, present193):
    found=set()
    proofs=[]
    for r in read(R332/'results.json'):
        if (r['status']!='excluded' or r['extensions']!=[193] or r['minimum']!=192
                or r['maximum_archive_far_omissions'] is not None):
            continue
        assert not any(r.get(k) for k in ('required','retained_connector','connector','native_endpoints'))
        ids=r['ids']
        assert set(ids)<=compatible and len(set(ids))==len(ids)
        rows=[extend_core(population[i],[193]) for i in ids]
        square=r.get('square_residual',False)
        if square:
            assert r['extended_prerequisite_digests']=={str(i):present193[i] for i in ids}
        assert all({34,42}<=s['far'] for s in rows)
        nv,nc=dimensions(rows,192,r,extra_literals=3*int(square))
        receipt=certificate(r,R332,{})
        found.update(ids)
        proofs.append(dict(ids=ids,square_at_34=square,cnf_sha256=r['cnf_sha256'],
                           variables=nv,clauses=nc,**receipt))
    assert found==compatible
    return proofs


def check_witness(record, rows_by_key, expected):
    ext=tuple(record['extensions'])
    ends=tuple(record.get('native_endpoints',[]))
    file=record['extended_file'] if ends else record['file']
    data=read(ROUND/file)
    i=data['long_index']
    path=data['vertices']
    row=rows_by_key[ext,i]
    assert i in record['ids'] and i in expected[ext,ends]
    assert data['edges']==len(path)-1>=192 and len(path)==len(set(path))
    assert all(0<=v<512 for v in path)
    assert all(((x^path[b]).bit_count()==1)==(b==a+1)
               for a,x in enumerate(path) for b in range(a+1,len(path)))
    assert {v for v in path if v<256}==row['native']|set(ends)
    assert set(ends)<={path[0],path[-1]}
    assert 290 in path[1:-1] and 298 not in path
    parts=[list(s) for _,s in groupby(path,lambda v:v>>8)]
    internal={tuple(sorted((p[0],p[-1]))) for p in parts[1:-1] if p[0]<256}
    assert set(row['pairs'][2:])<=internal
    return dict(file=file,edges=len(path)-1,long_index=i,
                vertex_pairs=len(path)*(len(path)-1)//2,extensions=ext,native_endpoints=ends)


def main():
    parser=ArgumentParser()
    parser.add_argument('--complete',action='store_true',help='Require all 968 cases without native 42')
    args=parser.parse_args()
    expected=classification()
    population,paths=reconstruct()
    dependencies,prior193=checked_dependencies(population,paths,expected)
    prior=inherited_no42(population,expected[(193,),()],prior193)
    old=unextended_bare()
    saved=read(HERE/'inherited.json')
    assert old['unextended_bare_ids']==saved['unextended_bare_ids']
    assert old['original_refutations']==saved['original_refutations']
    rows_by_key={(ext,i):extend_core(population[i],ext)
                 for (ext,ends),ids in expected.items() if not ends for i in ids}
    for (ext,ends),ids in expected.items():
        for i in ids:
            row=rows_by_key[ext,i]
            assert {34,42}<=row['far'] and 42 not in row['native']
            assert row['native'].intersection(ADJ[42])=={34}
            assert not set(ADJ[42]).intersection((*row['pairs'][2],*row['pairs'][3],*ends))
            assert all(not row['native'].intersection({e,*ADJ[e]}) for e in ends)
    file=ROUND/'results.json'
    raw=file.read_bytes() if file.exists() else b'[]'
    packed=read(ROUND/'compact.json') if (ROUND/'compact.json').exists() else {}
    checked={k:set() for k in expected}
    checked[(193,),()]=expected[(193,),()].copy()
    checked[(),()]=set(old['unextended_bare_ids'])
    decisions=[]
    witnesses=[]
    ignored=Counter()
    for r in json.loads(raw):
        if r['status']=='witness':
            witnesses.append(check_witness(r,rows_by_key,expected))
            continue
        if r['status']!='excluded':
            ignored[r['status']]+=1
            continue
        ext=tuple(r['extensions'])
        ends=tuple(r.get('native_endpoints',[]))
        ids=r['ids']
        assert ids and len(set(ids))==len(ids) and set(ids)<=expected[ext,ends]
        assert r['minimum']==192-len(ends)
        assert r['square_residual'] is True and r['square_at_34'] is True
        assert r['maximum_archive_far_omissions'] is None
        assert not any(r.get(k) for k in ('required','retained_connector','connector'))
        rows=[rows_by_key[ext,i] for i in ids]
        domain=set.union(*(s['far'] for s in rows))
        assert 34 in domain and 42 in domain and set(ADJ[34])&domain
        end_pins=sum(1+degree_clauses(len(set(ADJ[e])&domain),1,1) for e in ends)
        nv,nc=dimensions(rows,r['minimum'],r,extra_literals=3+end_pins)
        receipt=certificate(r,ROUND,packed)
        decisions.append(dict(ids=ids,extensions=ext,native_endpoints=ends,cnf_sha256=r['cnf_sha256'],
                              minimum=r['minimum'],variables=nv,clauses=nc,**receipt))
        checked[ext,ends].update(ids)
    groups=[dict(extensions=ext,native_endpoints=ends,total=len(ids),
                 covered=sorted(checked[ext,ends]),missing=sorted(ids-checked[ext,ends]))
            for (ext,ends),ids in sorted(expected.items())]
    covered=sum(len(g['covered']) for g in groups)
    aggregate_witness=witness(population)
    assert aggregate_witness['long_index']==569 and 42 in population[569]['native']
    report=dict(total_no42=968,covered_no42=covered,missing_no42=968-covered,
                bare_no193_covered=len(checked[(),()]),bare_no193_inherited=40,
                fresh_bare_no193_outside_inheritance=len(checked[(),()]-set(old['unextended_bare_ids'])),
                bare_with193_inherited=24,
                detached_covered=sum(len(v) for (_,ends),v in checked.items() if ends),
                threshold_for_untrimmed_path=192,native_42_present_dependencies=dependencies,
                aggregate_total=1936,aggregate_covered=968+covered,
                aggregate_191_witness_with_42=aggregate_witness,ledger_sha256=sha256(raw).hexdigest(),
                inherited_formulas=prior,checked_formulas=decisions,ignored_status_counts=ignored,groups=groups)
    report['verified_new_witnesses']=witnesses
    if args.complete:
        assert covered==968
    (HERE/'coverage.json').write_text(json.dumps(report,separators=(',',':'))+'\n')
    print({k:report[k] for k in ('covered_no42','bare_no193_covered','bare_with193_inherited',
                                 'detached_covered','aggregate_covered')})


if __name__=='__main__':
    main()
