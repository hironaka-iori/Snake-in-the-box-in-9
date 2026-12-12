"""Independently enumerate the rooted paths, then match witnesses and proof scopes."""
from argparse import ArgumentParser
from collections import defaultdict,Counter
from hashlib import sha256
from pathlib import Path
import json
import sys
import runpy

HERE=Path(__file__).resolve().parent
ROUND=HERE.parent
M=ROUND.parent
PRIOR=M/'337-shortening-the-longer-return'
helpers=runpy.run_path(str(PRIOR/'geometry/audit.py'))
from coverage import read,certificate,opposite_domain
from coverage_formulas import ADJ,dimensions
verify_path=helpers['verify_path']
R331=helpers['R331']
PREVIOUS=helpers['PREVIOUS']
sys.path.insert(0,str(PRIOR))
from rebuild34 import catalogue
from model import admissible_far


def rooted(region):
    """Extend at a single end, deleting the vacated site's remaining neighbours."""
    neighbours={v:sum(1<<w for w in region&set(ADJ[v])) for v in region}
    p=[69]
    paths=set()
    def step(tip,available):
        if len(p)==35:
            paths.add(tuple(p if tip>69 else p[::-1]))
            return
        options=available&neighbours[tip]
        rest=available^options
        while options:
            bit=options&-options
            options-=bit
            p.append(bit.bit_length()-1)
            step(p[-1],rest)
            p.pop()
    step(69,sum(1<<v for v in region-{69}))
    return paths


def native():
    fixed=read(R331/'census.json')
    region=set(fixed['regions'][1]['sites'])
    paths=read(PREVIOUS/'paths-34.json.gz')
    ids={i for i,p in enumerate(paths) if 69 in (p[0],p[-1])}
    assert len(ids)==168 and rooted(region)=={tuple(paths[i]) for i in ids}
    a,b=fixed['fixed']
    short,=read(R331/'maximum-18.json.gz')
    groups=defaultdict(list)
    rows={}
    for i in sorted(ids):
        p=paths[i]
        q=([42]+a,b,short,p)
        near=set().union(*q)
        assert len(near)==sum(map(len,q))==99 and 193 not in near
        assert sum(v.bit_count()%2==0 for v in near)==49
        for r in q:
            for k,u in enumerate(r):
                assert near.intersection(ADJ[u])==set(r[max(0,k-1):k]+r[k+1:k+2])
        partner=p[0]^p[-1]^69
        pairs=tuple(tuple(sorted((r[0],r[-1]))) for r in q)
        assert pairs==((36,42),(133,201),(161,178),(p[0],p[-1]))
        groups[partner].append(i)
        rows[i]=dict(index=i,native=near,pairs=pairs,far=opposite_domain(near,pairs))
    assert len(groups)==23 and len({frozenset(r['native']) for r in rows.values()})==168
    for state in catalogue(sorted(ids),[42]):
        row=rows[state['id']]
        assert row['native']==state['native'] and row['pairs']==state['pairs']
        assert row['far']==admissible_far(state)
    return rows,groups,paths


def check_decision(d,folder,packed,population):
    ids=d['ids']
    assert ids and len(set(ids))==len(ids) and set(ids)<=population.keys()
    assert d['status']=='excluded' and d['extensions']==[42] and d['maximum_archive_far_omissions'] is None
    assert not any(d.get(k) for k in ('square_residual','square_at_34','required','native_endpoints',
                                      'retained_connector','connector'))
    rows=[population[i] for i in ids]
    nv,nc=dimensions(rows,d['minimum'],d)
    receipt=certificate(d,folder,packed)
    return dict(ids=ids,minimum=d['minimum'],cnf_sha256=d['cnf_sha256'],variables=nv,clauses=nc,**receipt)


def main():
    parser=ArgumentParser()
    parser.add_argument('--complete',action='store_true',help='Require all 168 placements excluded at 192')
    args=parser.parse_args()
    population,groups,paths=native()
    lookup={frozenset(r['native']):i for i,r in population.items()}
    prior,=[r for r in read(PRIOR/'results.json') if r['status']=='excluded'
            and r['minimum']==190 and set(r['ids'])==set(groups[82])]
    previous=check_decision(prior,PRIOR,read(PRIOR/'compact.json'),population)
    upper={i:189 for i in groups[82]}
    lower={}
    verified={}
    files=[PRIOR/'geometry'/f'proposed-{i}.json' for i in (1695,2159)]
    files+=sorted(ROUND.glob('witness-*.json'))
    for file in files:
        w=verify_path(file,population,lookup)
        i=w['index34']
        if file.parent==PRIOR/'geometry':
            assert file.stem=='proposed-'+str(i) and w['edges']==179
        F=w.pop('far')
        w['absent_388_389']=not F&{388,389}
        w['compatible_long_ids']=[j for j,r in population.items()
                                   if r['pairs']==population[i]['pairs'] and
                                   not F.intersection(v+256 for v in paths[j][1:-1])]
        assert i in w['compatible_long_ids']
        lower[i]=max(lower.get(i,0),w['edges'])
        verified[file.name]=w
    packed=read(ROUND/'compact.json') if (ROUND/'compact.json').exists() else {}
    raw=(ROUND/'results.json').read_bytes()
    decisions=[]
    ignored=Counter()
    for r in json.loads(raw):
        if r['status']=='witness':
            w=verified[r['file']]
            assert w['index34']==r['long_index'] and w['index34'] in r['ids']
            assert w['edges']==r['edges']>=r['minimum'] and w['checked_pairs']==r['verified_pairs']
        elif r['status']=='excluded':
            decisions.append(check_decision(r,ROUND,packed,population))
            for i in r['ids']:
                upper[i]=min(upper.get(i,512),r['minimum']-1)
        else:
            ignored[r['status']]+=1
    for w in verified.values():
        for i in w['compatible_long_ids']:
            assert upper.get(i,512)>=w['edges']
    missing=sorted(i for i in population if upper.get(i,512)>=192)
    if args.complete:
        assert not missing
    report=dict(placements=len(population),covered_at_192=len(population)-len(missing),missing_at_192=missing,
                grouped_by_other_tip={k:dict(ids=g,covered=sum(upper.get(i,512)<192 for i in g),
                     largest_verified=max((lower[i] for i in g if i in lower),default=None),
                     maximum_upper=max(upper[i] for i in g) if set(g)<=upper.keys() else None)
                     for k,g in sorted(groups.items())},
                bounds=[dict(id=i,lower=lower.get(i),upper=upper.get(i)) for i in population],
                inherited_tip82=previous,verified_paths=verified,verified_pairs=sum(w['checked_pairs'] for w in verified.values()),
                results_sha256=sha256(raw).hexdigest(),proofs=decisions,ignored=ignored,
                checked_formulas_by_threshold=Counter(d['minimum'] for d in decisions))
    (HERE/'coverage.json').write_text(json.dumps(report,separators=(',',':'))+'\n',encoding='utf8')
    print({k:report[k] for k in ('placements','covered_at_192','verified_pairs','checked_formulas_by_threshold')})
    print('Marked placements', [x for x in report['bounds'] if x['id'] in (1695,2159)])


if __name__=='__main__':
    main()
