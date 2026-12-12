"""Match the complete rooted native census to the 34-edge decisions and ordered witnesses."""
from argparse import ArgumentParser
from collections import Counter,defaultdict
from hashlib import sha256
from itertools import groupby
from pathlib import Path
import json
import sys

HERE=Path(__file__).resolve().parent
ROUND=HERE.parent
M=ROUND.parent
R331=M/'331-rebuilding-the-longer-return'
R334=M/'334-rebuilding-all-long-returns'
PREVIOUS=M/'336-removing-the-native-extension/next'
sys.path.insert(0,str(R334/'geometry'))
from coverage import certificate,opposite_domain,read
from coverage_formulas import ADJ,dimensions
EXTRA_PAIRS={(26,88),(88,122)}


def native():
    a,b=read(R331/'census.json')['fixed']
    short,=read(R331/'maximum-18.json.gz')
    arms=[[42]+a,b,short]
    paths=read(PREVIOUS/'paths-34.json.gz')
    region=set(read(R331/'census.json')['regions'][1]['sites'])
    rooted=read(R331/'audit/census-59.json')['by_start']['82']
    assert rooted['edges']==34 and rooted['directed_count']==128
    assert paths==sorted(paths) and len(paths)==3580
    rows={}
    groups=defaultdict(list)
    seen=set()
    for i,p in enumerate(paths):
        if 82 not in (p[0],p[-1]) and (p[0],p[-1]) not in EXTRA_PAIRS:
            continue
        assert len(p)==len(set(p))==35 and set(p)<=region and p[0]<p[-1]
        assert tuple(p) not in seen
        seen.add(tuple(p))
        parts=arms+[p]
        near=set().union(*parts)
        assert len(near)==99 and 193 not in near and 42 in near
        assert sum(v.bit_count()%2==0 for v in near)==49
        for path in parts:
            for k,v in enumerate(path):
                assert near.intersection(ADJ[v])==set(path[max(0,k-1):k]+path[k+1:k+2])
        pairs=tuple(tuple(sorted((r[0],r[-1]))) for r in parts)
        assert pairs[:3]==((36,42),(133,201),(161,178))
        groups[pairs[3]].append(i)
        rows[i]=dict(index=i,native=near,pairs=pairs,far=opposite_domain(near,pairs))
    assert sum(len(ids) for pair,ids in groups.items() if 82 in pair)==rooted['directed_count']
    assert len(groups)==14 and all(len(groups[p])==7 for p in EXTRA_PAIRS) and len(rows)==142
    assert min(tuple(rooted['path']),tuple(reversed(rooted['path']))) in seen
    # Compare with the actual formula builder without instantiating large formulas.
    sys.path.insert(0,str(ROUND))
    from rebuild34 import catalogue
    from model import admissible_far
    for state in catalogue(sorted(rows),[42]):
        r=rows[state['id']]
        assert r['native']==state['native'] and r['pairs']==state['pairs']
        assert r['far']==admissible_far(state)
    return rows,groups,paths


def mirror_extensions(rows,paths):
    longer=read(R331/'maximum-59.json.gz')
    indices={frozenset(p):i for i,p in enumerate(longer)}
    stored=read(PREVIOUS/'extensions.json.gz')
    summary={}
    for i in rows:
        p=paths[i]
        options=[]
        for t in (p[0],p[-1]):
            for u in ADJ[t]:
                if u in rows[i]['native'] or set(ADJ[u])&rows[i]['native']!={t}:
                    continue
                j=indices.get(frozenset(p+[u]))
                assert j is not None
                q=p+[u] if p[-1]==t else [u]+p
                assert q in (longer[j],longer[j][::-1])
                options.append(dict(tip=t,new_tip=u,forbidden_mirror=256+u,long35=j))
        key=lambda d:(d['tip'],d['new_tip'],d['long35'])
        assert sorted(options,key=key)==sorted(stored[i]['extensions'],key=key)
        if rows[i]['pairs'][3] in EXTRA_PAIRS:
            assert not options
        if i in (1645,1652,2641,2643):
            summary[i]=sorted(options,key=key)
    assert [r['forbidden_mirror'] for r in summary[1645]]==[322,339,370]
    assert [r['forbidden_mirror'] for r in summary[2643]]==[322,339]
    return summary


def verify_path(file,rows,lookup,expected=None):
    d=read(file)
    path=d['vertices']
    assert len(path)==len(set(path)) and len(path)-1==d['edges'] and all(0<=v<512 for v in path)
    for i,v in enumerate(path):
        assert all(((v^path[j]).bit_count()==1)==(j==i+1) for j in range(i+1,len(path)))
    native=frozenset(v for v in path if v<256)
    i=lookup[native]
    if expected is not None:
        assert i==expected
    for key in ('index34','long_index'):
        if key in d:
            assert d[key]==i
    groups=[list(g) for _,g in groupby(path,lambda v:v>>8)]
    near=[(k,p) for k,p in enumerate(groups) if p[0]<256]
    assert len(near)==4 and sorted(len(p) for _,p in near)==[14,14,35,36]
    occupied=[tuple(sorted((p[0],p[-1]))) for _,p in near]
    assert set(occupied)==set(rows[i]['pairs'])
    returned={tuple(sorted((p[0],p[-1]))) for k,p in near if k not in (0,len(groups)-1)}
    assert set(rows[i]['pairs'][2:])<=returned
    return dict(file=file.relative_to(M).as_posix(),edges=len(path)-1,index34=i,
                checked_pairs=len(path)*(len(path)-1)//2,global_ends=[path[0],path[-1]],
                far=set(path)-native)


def main():
    parser=ArgumentParser()
    parser.add_argument('--complete',action='store_true',help='Require all 128 tip-82 placements excluded at 192')
    parser.add_argument('--complete-all',action='store_true',help='Also require the two seven-placement groups')
    args=parser.parse_args()
    population,groups,paths=native()
    mirrors=mirror_extensions(population,paths)
    lookup={frozenset(r['native']):i for i,r in population.items()}
    assert len(lookup)==142
    inherited=[]
    seeds=read(PREVIOUS/'eight-seeds.json')
    for seed in seeds:
        i=seed['index34']
        path=R334/'near'/seed['source_file']
        w=verify_path(path,population,lookup,i)
        assert w['edges']==189 and w['checked_pairs']==seed['pair_comparisons']
        assert set(w['far'])=={256+j for j in range(256) if int(seed['far_hex'],16)>>j&1}
        w['archive_index']=seed['archive']
        w['occupied_extension_mirrors']=sorted(w['far']&{e['forbidden_mirror'] for e in mirrors[i]})
        w.pop('far')
        inherited.append(w)
    assert Counter(w['index34'] for w in inherited)=={1645:3,1652:3,2641:1,2643:1}
    for i,edges in ((1621,184),(1654,183)):
        w=verify_path(PREVIOUS/f'witness-{edges}-long34-{i}.json',population,lookup,i)
        assert w['edges']==edges
        w.pop('far')
        inherited.append(w)
    outside=[]
    for file in sorted(HERE.glob('other-tip-*.json')):
        i=read(file)['index34']
        assert population[i]['pairs'][3] in EXTRA_PAIRS
        w=verify_path(file,population,lookup,i)
        w.pop('far')
        outside.append(w)
    sample=next(iter(population))
    fixed=population[sample]['native']-set(paths[sample])
    proposed=[]
    for file in sorted(HERE.glob('proposed-*.json')):
        i=read(file)['index34']
        p=paths[i]
        tips=(p[0],p[-1])
        assert (i,tips) in ((1695,(26,69)),(2159,(69,122)))
        assert not read(PREVIOUS/'extensions.json.gz')[i]['extensions']
        near=fixed|set(p)
        for j,v in enumerate(p):
            assert near.intersection(ADJ[v])==set(p[max(0,j-1):j]+p[j+1:j+2])
        pairlist=population[sample]['pairs'][:3]+(tips,)
        w=verify_path(file,{i:dict(pairs=pairlist)},{frozenset(near):i},i)
        w.pop('far')
        proposed.append(w)
    file=ROUND/'results.json'
    raw=file.read_bytes() if file.exists() else b'[]'
    records=json.loads(raw)
    packed=read(ROUND/'compact.json') if (ROUND/'compact.json').exists() else {}
    current={}
    for file in sorted(ROUND.rglob('witness*.json')):
        w=verify_path(file,population,lookup)
        w.pop('far')
        current[file.relative_to(ROUND).as_posix()]=w
    decisions=[]
    upper={}
    ignored=Counter()
    for r in records:
        ids=r['ids']
        assert ids and len(ids)==len(set(ids)) and set(ids)<=population.keys()
        assert r['extensions']==[42] and r['maximum_archive_far_omissions'] is None
        assert not any(r.get(k) for k in ('square_residual','square_at_34','required','native_endpoints','retained_connector','connector'))
        if r['status']=='witness':
            w=current[r['file']]
            assert w['index34']==r['long_index'] and w['index34'] in ids
            assert w['edges']==r['edges']>=r['minimum'] and w['checked_pairs']==r['verified_pairs']
            continue
        if r['status']!='excluded':
            ignored[r['status']]+=1
            continue
        rows=[population[i] for i in ids]
        nv,nc=dimensions(rows,r['minimum'],r)
        receipt=certificate(r,ROUND,packed)
        decisions.append(dict(ids=ids,minimum=r['minimum'],cnf_sha256=r['cnf_sha256'],
                              variables=nv,clauses=nc,**receipt))
        for i in ids:
            upper[i]=min(upper.get(i,r['minimum']-1),r['minimum']-1)
    lower={}
    for w in inherited+outside+list(current.values()):
        i=w['index34']
        lower[i]=max(lower.get(i,0),w['edges'])
        assert i not in upper or lower[i]<=upper[i]
    principal={i for p,ids in groups.items() if 82 in p for i in ids}
    missing=sorted(i for i in principal if upper.get(i,192)>=192)
    if args.complete or args.complete_all:
        assert not missing
    comparison=[]
    for p in sorted(EXTRA_PAIRS):
        ids=groups[p]
        open_ids=sorted(i for i in ids if upper.get(i,192)>=192)
        comparison.append(dict(tips=p,ids=ids,covered_at_192=len(ids)-len(open_ids),missing_at_192=open_ids,
                               maximum_upper=max(upper[i] for i in ids) if all(i in upper for i in ids) else None,
                               largest_witness=max((lower[i] for i in ids if i in lower), default=None)))
        if args.complete_all:
            assert not open_ids
    report=dict(placements=128,tip_pairs=[dict(tips=p,ids=ids) for p,ids in sorted(groups.items()) if 82 in p],
                covered_at_192=128-len(missing),missing_at_192=missing,ledger_sha256=sha256(raw).hexdigest(),
                principal_covered_by_threshold={level:sum(upper.get(i,512)<level for i in principal)
                                                for level in (190,191,192)},
                checked_formulas_by_threshold=Counter(r['minimum'] for r in decisions),
                best_witness_length=max(lower[i] for i in principal if i in lower),
                family_upper=max(upper[i] for i in principal) if principal<=upper.keys() else None,
                additional_tip_groups=comparison,total_across_three_families=142,
                total_covered_at_192=128-len(missing)+sum(g['covered_at_192'] for g in comparison),
                bounds=[dict(id=i,lower=lower.get(i),upper=upper.get(i)) for i in sorted(population)],
                inherited_witnesses=inherited,current_witnesses=current,extension_mirrors=mirrors,
                witnesses_outside_the_tip_82_family=outside,
                proposed_next_placements=proposed,
                proofs=decisions,ignored_status_counts=ignored)
    (HERE/'coverage.json').write_text(json.dumps(report,separators=(',',':'))+'\n')
    print(dict(covered_at_192=report['covered_at_192'],independent_formula_dimensions=len(decisions),
               additional_covered=[g['covered_at_192'] for g in comparison],
               inherited_witnesses=len(inherited),current_witnesses=len(current),largest_witness=max(lower.values())))


if __name__=='__main__':
    main()
