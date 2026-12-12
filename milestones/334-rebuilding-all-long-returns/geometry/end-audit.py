"""Independently check the groups and pinned-formula dimensions for detached native sites."""
from argparse import ArgumentParser
from hashlib import sha256
import json

from coverage import HERE, ROUND, R332, certificate, opposite_domain, read, reconstruct
from coverage_formulas import ADJ, degree_clauses, dimensions


def extend_core(row, extensions):
    native=row['native'].copy()
    pairs=list(row['pairs'])
    if 42 not in extensions:
        native.remove(42)
        pairs[0]=(34,36)
    if 193 in extensions:
        assert native.intersection(ADJ[193])=={201}
        native.add(193)
        pairs[1]=(133,193)
    return dict(native=native,pairs=tuple(pairs),far=opposite_domain(native,pairs))


def inherited_bare(population, compatible):
    checked=set()
    cases=[]
    for record in read(R332/'results.json'):
        if (record['status']!='excluded' or record['extensions']!=[42,193]
                or record['minimum']!=192 or record['maximum_archive_far_omissions'] is not None):
            continue
        assert not any(record.get(k) for k in ('square_residual','required','retained_connector','connector'))
        ids=record['ids']
        assert set(ids)<=compatible and len(set(ids))==len(ids)
        rows=[extend_core(population[i],[42,193]) for i in ids]
        nv,nc=dimensions(rows,192,record)
        status=certificate(record,R332,{})
        checked.update(ids)
        cases.append(dict(ids=ids,cnf_sha256=record['cnf_sha256'],variables=nv,clauses=nc,**status))
    assert checked==compatible and len(checked)==24
    return cases


def main():
    parser=ArgumentParser()
    parser.add_argument('--complete',action='store_true')
    args=parser.parse_args()
    population,_=reconstruct()
    expected={}
    for state in read(HERE/'extra.json')['states']:
        if not state['site_42']:
            continue
        ext=(42,193) if state['site_193'] else (42,)
        if state['site_193']:
            compatible={i for group in state['maximal_free_site_sets'] for i in group['long_indices']}
        for group in state['endpoint_decision_groups']:
            expected[ext,tuple(group['native_singletons'])]=set(group['long_indices'])
    folder=ROUND/'endpoints.json'
    raw=folder.read_bytes() if folder.exists() else b'[]'
    checked={k:set() for k in expected}
    packed=read(ROUND/'compact.json') if (ROUND/'compact.json').exists() else {}
    audits=[]
    for record in json.loads(raw):
        if record['status']!='excluded':
            continue
        extensions=tuple(record['extensions'])
        ends=tuple(record['native_endpoints'])
        key=(extensions,ends)
        ids=record['ids']
        assert len(set(ids))==len(ids) and set(ids)<=expected[key]
        assert record['minimum']==192-len(ends)
        assert record['maximum_archive_far_omissions'] is None and not record['square_residual']
        assert not any(record.get(k) for k in ('required','retained_connector','connector'))
        rows=[extend_core(population[i],extensions) for i in ids]
        domain=set.union(*(r['far'] for r in rows))
        for e in ends:
            assert all(not r['native'].intersection({e,*ADJ[e]}) for r in rows)
        pins=sum(1+degree_clauses(len(domain.intersection(ADJ[e])),1,1) for e in ends)
        nv,nc=dimensions(rows,record['minimum'],record,extra_literals=pins)
        status=certificate(record,ROUND,packed)
        audits.append(dict(extensions=extensions,detached=ends,ids=ids,
                           minimum=record['minimum'],cnf_sha256=record['cnf_sha256'],
                           variables=nv,clauses=nc,**status))
        checked[key].update(ids)
    groups=[dict(extensions=ext,detached=ends,expected=sorted(ids),covered=sorted(checked[ext,ends]),
                 missing=sorted(ids-checked[ext,ends])) for (ext,ends),ids in sorted(expected.items())]
    total=sum(len(g['expected']) for g in groups)
    covered=sum(len(g['covered']) for g in groups)
    assert total==86
    if args.complete:
        assert total==covered
    earlier=inherited_bare(population,compatible)
    report=dict(endpoint_ledger_sha256=sha256(raw).hexdigest(),covered=covered,total=total,
                inherited_bare_193_cases=earlier,inherited_bare_193_placements=len(compatible),
                independent_formula_dimensions=len(audits),groups=groups,cases=audits)
    (HERE/'end-audit.json').write_text(json.dumps(report,separators=(',',':'))+'\n')
    print({k:report[k] for k in ('covered','total','independent_formula_dimensions')})


if __name__=='__main__':
    main()
