"""Verify class equivalences and each stated parity lower bound without searching for its map."""
from itertools import combinations
import gzip
import json
from classes import HERE,M,ROUND,cases,components,meetings,read
from witnesses import check


def main():
    families=cases()
    classes=read(HERE/'classes.json')
    expected={frozenset((a,b)) for group in classes['classes_by_family'] for a,b in combinations(group,2)}
    found=set()
    for a,b in combinations(families,2):
        A,P=families[a]
        B,Q=families[b]
        if sorted(map(len,components(A)))!=sorted(map(len,components(B))):
            continue
        matches=meetings(A,P,B)
        if any(set(t['required_ports'])==Q for t in matches):
            found.add(frozenset((a,b)))
    assert expected==found
    parent=read(ROUND/'geometry/catalogue.json')
    bank=read(M.parent/'work/bank9.json')
    bounds=read(HERE/'far-edits.json')
    for name,(native,required_ports) in families.items():
        F={v for v in parent[name.split('/')[0]]['ordered_vertices'] if v>=256}
        R={v+256 for v in required_ports}
        fixed=native|R
        excluded=set(bounds[name]['locally_forbidden_old_far_vertices'])
        # Directly add each claimed forbidden site. Reject only a branch point or a cycle.
        for v in excluded:
            U=fixed|{v}
            assert v in F-fixed
            component={v}
            queue=[v]
            for x in queue:
                for j in range(9):
                    y=x^(1<<j)
                    if y in U and y not in component:
                        component.add(y)
                        queue.append(y)
            degrees=[sum((x^(1<<j)) in component for j in range(9)) for x in component]
            assert max(degrees)>2 or sum(degrees)>=2*len(component)
        for threshold,r in bounds[name]['bounds'].items():
            t=int(threshold)
            for q,claim in enumerate(r['parities']):
                count=sum(v.bit_count()%2==q for v in excluded)
                placed=claim['placement']
                if placed:
                    path=bank[placed['record']]['vertex_sequence']
                    mask=placed['axis_images']
                    assert sorted(mask)==list(range(9))
                    image={placed['translation']^sum(1<<mask[k] for k in range(9) if x>>k&1) for x in path}
                    amount=sum(v.bit_count()%2==q for v in (fixed|(F-excluded))&image)
                    assert amount==placed['overlap']
                    count+=max(0,amount-(93 if t==191 else 92))
                assert count==claim['old_far_omissions_at_least']
            assert sum(d['old_far_omissions_at_least'] for d in r['parities'])==r['far_removed']
            assert r['far_added']==r['far_removed']+t+1-len(native)-len(F)
    previous=M/'328-rebuilding-a-near-record-double-return'
    row,=[g for g in json.loads(gzip.decompress((previous/'audit/ordered-joins.json.gz').read_bytes()))
           if g['case']=='180' and g['add']==[133]]
    selected='near190-any/0'
    runs=components(families[selected][0])
    exclusions={}
    for order in row['orders']:
        ends=order['ends']
        for reverse in (False,True):
            required=ends[0][0] if reverse else ends[-1][-1]
            if required not in (36,42):
                continue
            p=[]
            if order['far_start']:
                p.append(ends[0][0]+256)
            for i,(a,b) in enumerate(ends):
                run,=[q for q in runs if {q[0],q[-1]}=={a,b}]
                p.extend(run if run[0]==a else run[::-1])
                if str(i) in order['opposite_connectors']:
                    p.extend(v+256 for v in order['opposite_connectors'][str(i)])
            if order['far_end']:
                p.append(ends[-1][-1]+256)
            if reverse:
                p.reverse()
            assert p[-2:]==[required,required+256]
            p=p[:-1]
            assert required+256 not in p
            w=check(p,len(p)-1,parent)
            assert selected in w['families']
            exclusions.setdefault(required,dict(**w,vertices=p))
    assert set(exclusions)=={36,42}
    (HERE/'independent.json').write_text(json.dumps(dict(pairs_examined=1225,equivalent_pairs=len(found),
        parity_claims_replayed=2*2*len(families),examples_with_328_port_absent=exclusions),
        separators=(',',':'))+'\n',encoding='ascii')
    print(len(found),'equivalent pairs;',[(k,v['edges']) for k,v in exclusions.items()])


if __name__=='__main__':
    main()
