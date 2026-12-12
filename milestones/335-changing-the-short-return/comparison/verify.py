"""Independent all-pair and exact native-placement replay for Round 335."""
from collections import Counter,defaultdict
from hashlib import sha256
from itertools import combinations,groupby
from pathlib import Path
import gzip
import json

HERE=Path(__file__).resolve().parent
ROUND=HERE.parent
M=ROUND.parent


def read(path):
    return json.loads(gzip.decompress(path.read_bytes()) if path.suffix=='.gz' else path.read_bytes())


def catalogue(sites):
    paths=[]
    for chosen in combinations(sorted(sites),13):
        ns={v:[u for u in chosen if (v^u).bit_count()==1] for v in chosen}
        tips=[v for v in chosen if len(ns[v])==1]
        if len(tips)!=2 or any(len(a) not in (1,2) for a in ns.values()):continue
        path=[tips[0]];prev=None
        while path[-1]!=tips[1]:
            after=next(v for v in ns[path[-1]] if v!=prev)
            prev=path[-1]
            path.append(after)
        if len(path)==13:paths.append(path)
    assert len(paths)==11
    return sorted(paths)


def fingerprint(p):
    def letters(q):
        idx={}
        return bytes(idx.setdefault(u^v,len(idx)) for u,v in zip(q,q[1:]))
    return sha256(min(letters(p),letters(p[::-1]))).hexdigest()


def inspect(p,a,b,short,long):
    assert len(p)==len(set(p)) and all(type(v)==int and 0<=v<512 for v in p)
    adjacent=0;pairs=0
    for j,v in enumerate(p):
        for i in range(j):
            one=(p[i]^v).bit_count()==1
            assert one==(j-i==1)
            adjacent+=one;pairs+=1
    groups=[list(q) for _,q in groupby(p,lambda v:v//256)]
    native={frozenset(q) for q in groups if q[0]<256}
    fixed={frozenset(a),frozenset(b)}
    remain=native-fixed
    assert len(native)==4 and len(remain)==2 and fixed<=native
    internal={frozenset(q) for q in groups[1:-1] if q[0]<256}
    assert remain<=internal
    sidx,s=next((i,q) for i,q in enumerate(short) if frozenset(q) in remain)
    lidx,l=next((i,q) for i,q in enumerate(long) if frozenset(q) in remain)
    assert {frozenset(s),frozenset(l)}==remain
    assert {u for q in native for u in q}==set(a+b+s+l)
    req=sorted({v+256 for q in (s,l) for v in (q[0],q[-1])})
    assert set(req)<=set(p) and adjacent==len(p)-1
    return dict(edges=len(p)-1,vertices=len(p),pairs=pairs,adjacent_pairs=adjacent,
                exact_native=True,both_returns_nonterminal=True,short_index=sidx,long_index=lidx,
                required_far_mirrors=req,horizontal_lengths=[len(q)-1 for q in groups],
                ordered_sha256=sha256(b''.join(v.to_bytes(2,'little') for v in p)).hexdigest(),
                isometry_class_sha256=fingerprint(p))


def main():
    source=M/'331-rebuilding-the-longer-return'
    prior=M/'334-rebuilding-all-long-returns/near'
    c=read(source/'census.json');a,b=c['fixed'];a=[42]+a
    s=catalogue(c['regions'][0]['sites']);l=read(source/'maximum-59.json.gz')
    assert len(l)==858
    receipts={}
    for f in sorted(ROUND.rglob('witness-*.json')):
        if f==HERE/'witness-verification.json':continue
        d=read(f);r=inspect(d['vertices'],a,b,s,l)
        assert r['edges']==d['edges'] and r['long_index']==d['long_index'] and r['short_index']==d['short_index']
        if 'choice_index' in d:assert d['choice_index']==11*r['long_index']+r['short_index']
        if 'extensions' in d:assert d['extensions']==[42]
        receipts[f.relative_to(ROUND).as_posix()]=r
    local=ROUND/'geometry/local.json.gz'
    if local.exists():
        for i,d in enumerate(read(local)['best_for_each_reached_placement']):
            r=inspect(d['vertices'],a,b,s,l)
            assert (r['edges'],r['long_index'],r['short_index'])==(d['edges'],d['long'],d['short'])
            receipts[f'geometry/local.json.gz[{i}]']=r
    inherited={}
    for f in sorted(prior.glob('witness-188-12-35-*.json'))+sorted(prior.glob('exchanged-188-long408-*.json')):
        d=read(f);r=inspect(d['vertices'],a,b,s,l)
        assert r['edges']==188 and r['short_index']==10 and r['long_index'] in (378,408)
        if 'long_index' in d:assert r['long_index']==d['long_index']
        if 'long_index_if_35' in d:assert r['long_index']==d['long_index_if_35']
        inherited[f.name]=r
    attainers={}
    for g in ('191','190','189','189-extra','188'):
        data=read(prior/f'bank-{g}.json.gz')
        for row in data['exact_two_returns'].get('12-35',[]):
            key=f'{row["long_index_if_35"]}/{row["short_index_if_12"]}'
            if key in attainers and attainers[key]['edges']>=row['edges']:continue
            result=inspect(row['vertices'],a,b,s,l)
            assert result['short_index']==row['short_index_if_12'] and result['long_index']==row['long_index_if_35']
            assert result['edges']==row['edges']
            attainers[key]=dict(**result,bank=g,archive_index=row['archive_index'])
    bounds={}
    decisions=ROUND/'results.json'
    if decisions.exists():
        for row in read(decisions):
            if row['status']!='excluded':continue
            assert [11*i+j for i,j in row['long_and_short']]==row['ids']
            for i,j in row['long_and_short']:
                key=f'{i}/{j}'
                bound=row['minimum']-1
                if key not in bounds or bounds[key]['reported_upper']>bound:
                    bounds[key]=dict(reported_upper=bound,proof=row.get('proof'))
    all_evidence=list(receipts.items())+list(inherited.items())+[(f'archive:{k}',v) for k,v in attainers.items()]
    for source,row in all_evidence:
        k=f'{row["long_index"]}/{row["short_index"]}'
        if k not in bounds:continue
        assert row['edges']<=bounds[k]['reported_upper']
        if row['edges']==bounds[k]['reported_upper']:
            bounds[k].setdefault('attaining_witnesses',[]).append(source)
    out=dict(short_paths=s,new_witnesses=receipts,previous_188_witnesses=inherited,
             previous_archive_best_by_long_short=attainers,attainment_against_reported_bounds=bounds)
    (HERE/'witness-verification.json').write_text(json.dumps(out,indent=1)+'\n')
    print('New',len(receipts),Counter(r['edges'] for r in receipts.values()),
          'previous 188',len(inherited),'archive attainment pairs',len(attainers))


if __name__=='__main__':main()
