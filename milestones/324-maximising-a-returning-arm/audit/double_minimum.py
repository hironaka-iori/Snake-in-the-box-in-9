"""Audit double-return minima by enumerating only the universal equality configuration."""
from collections import Counter
from itertools import combinations,groupby,permutations,product
import json
from replay import HERE, M, N, induced, read


def chordless(path):
    if len(set(path))!=len(path):
        return False
    index={v:i for i,v in enumerate(path)}
    return all({index[v^(1<<b)] for b in range(9) if v^(1<<b) in index}
               =={j for j in (i-1,i+1) if 0<=j<len(path)} for i,v in enumerate(path))


def equality(core):
    holes={v for v in range(256) if all((v^w).bit_count()>=2 for w in core)}
    triples=[(a,t,b) for t in sorted(holes) for a,b in combinations(sorted(N[t]&holes),2)]
    pairs=[(r,s) for r,s in combinations(triples,2) if all((v^w).bit_count()>=2 for v in r for w in s)]
    counts=Counter()
    candidate=None
    for pair in pairs:
        for r,s in permutations(pair):
            for a,b,c in product((core,core[::-1]),(r,r[::-1]),(s,s[::-1])):
                counts['orders_and_orientations']+=1
                u,v=a[-1],b[0]
                x,y=b[-1],c[0]
                if (u^v).bit_count()!=2 or (x^y).bit_count()!=2:
                    continue
                counts['both_pairs_at_distance_two']+=1
                for g,h in product(sorted(N[u]&N[v]),sorted(N[x]&N[y])):
                    p=list(a)+[u+256,g+256,v+256]+list(b)+[x+256,h+256,y+256]+list(c)+[c[-1]+256]
                    counts['middle_site_pairs']+=1
                    if chordless(p):
                        counts['valid_at_102']+=1
                        if candidate is None:
                            candidate=p
    return dict(anticomplete_triple_pairs=len(pairs),**counts),candidate


def check_record(r,core):
    p=r['vertices']
    induced(p,9)
    runs=[list(g) for _,g in groupby(p,key=lambda v:v//256)]
    low=[(i,q) for i,q in enumerate(runs) if q[0]<256]
    assert len(low)==3
    middle=[(i,q) for i,q in low if any(q[j:j+len(core)] in (core,core[::-1]) for j in range(len(q)-len(core)+1))]
    assert len(middle)==1
    for i,q in low:
        if i==middle[0][0]:
            continue
        assert 0<i<len(runs)-1 and len(q)>=3
        assert runs[i-1][-1]==q[0]+256 and runs[i+1][0]==q[-1]+256
    return dict(edges=len(p)-1,crossings=len(runs)-1,facet_runs=[len(q)-1 for q in runs])


def main():
    donors={r['donor_index']:r['path'] for r in read(M/'248-rooted-arm-capacity/parents.json')['rows']}
    source=read(HERE.parent/'shortest-double.json')
    longer=read(HERE.parent/'two-return-constructions.json')
    rows={}
    for k,r in source.items():
        d,i,e=map(int,k.split('-'))
        core=donors[d][i:i+e+1]
        minimum=check_record(r,core)
        counts,p=equality(core)
        assert minimum['edges']==r['minimum_edges']==102+int(p is None)
        row=dict(equality_candidates=counts,shortest_record=minimum)
        if p is not None:
            row['independent_102']=p
        if k in longer:
            row['long_record']=check_record(longer[k],core)
            assert row['long_record']['edges']==longer[k]['edges']
            assert row['long_record']['facet_runs']==longer[k]['facet_runs']
        rows[k]=row
    assert set(longer)<=set(rows)
    (HERE/'double-return-evidence.json').write_text(json.dumps(rows,separators=(',',':'))+'\n',
                                                 encoding='utf8',newline='\n')
    print([(k,r['equality_candidates'].get('valid_at_102',0),r.get('long_record',{}).get('edges')) for k,r in rows.items()])


if __name__=='__main__':
    main()
