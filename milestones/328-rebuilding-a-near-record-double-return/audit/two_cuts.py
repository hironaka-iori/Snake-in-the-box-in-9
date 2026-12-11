"""Native supports and crossing choices after deleting a total of two return tips."""
from collections import Counter
from itertools import combinations_with_replacement
import json
from geometry import HERE, RUNS, native, retained


def main():
    reference=set().union(*RUNS)
    prior=native.read(HERE.parent/'native-cases.json')
    groups={}
    profiles={}
    for pair in combinations_with_replacement(range(4),2):
        t=[pair.count(i) for i in range(4)]
        profile=','.join(map(str,t))
        marked=[RUNS[1],RUNS[0][t[0]:len(RUNS[0])-t[1]],RUNS[2][t[2]:len(RUNS[2])-t[3]]]
        fixed=set().union(*marked)
        internal=set().union(*(q[1:-1] for q in marked))
        options=sorted(v for v in native.ALL-fixed if not native.N[v]&internal)
        keys=[]
        for bits in range(1<<len(options)):
            s=fixed|{v for i,v in enumerate(options) if bits>>i&1}
            components=native.components(s)
            if not components:
                continue
            ordered=[]
            for q in marked:
                run=next((p for p in components if retained(p,q)),None)
                if run is None or run in ordered:
                    break
                ordered.append(run)
            if len(ordered)!=3:
                continue
            extra=[p for p in components if p not in ordered]
            assert all(len(p)<=2 for p in extra)
            key=','.join(map(str,sorted(s^reference))) or 'intact'
            keys.append(key)
            if key in groups:
                assert groups[key]['runs']==ordered+extra
                groups[key]['profiles'].append(t)
                continue
            ports={p[i] for p in ordered[1:] for i in (0,-1)}|{p[0] for p in extra if len(p)==1}
            doubletons=[p for p in extra if len(p)==2]
            orders=Counter()
            for rs,l,r in native.orders(ordered+extra):
                status,_=native.realise(rs,l,r)
                assert status=='realised'
                orders[2*len(rs)-2+int(l)+int(r)]+=1
            groups[key]=dict(runs=ordered+extra,profiles=[t],inherits_one_cut=key in prior,
                             required_ports=sorted(ports),required_far_vertices=sorted(256+v for v in ports),
                             main_at_least_one_port=[ordered[0][0],ordered[0][-1]],
                             optional_components=extra,exactly_one_port_groups=doubletons,
                             realised_orders_by_crossings=orders)
        profiles[profile]=dict(trim=t,retained=marked,candidate_sites=options,native_keys=keys,
                               inherited=sum(k in prior for k in keys))
    assert set(prior)<=set(groups)
    result=dict(trim_order=['34-edge start','34-edge finish','13-edge start','13-edge finish'],
                runs_order=['47-edge arm','first designated return','second designated return','optional components'],
                port_coordinates='projected native labels except required_far_vertices',profiles=profiles,groups=groups)
    (HERE/'two_cuts.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8',newline='\n')
    print('masks',len(groups),'prior',len(prior),'extra components',
          Counter(tuple(len(c) for c in r['optional_components']) for r in groups.values()),
          'orders',sum(sum(r['realised_orders_by_crossings'].values()) for r in groups.values()))
    print('doubleton keys',[k for k,r in groups.items() if r['exactly_one_port_groups']])


if __name__=='__main__':
    main()
