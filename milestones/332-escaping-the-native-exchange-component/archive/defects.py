"""Locate degree and connectivity obstructions in the best mirror-compatible unions."""
from collections import deque
import json
from placements import HERE,PRIOR,bits,read


def graph(sites):
    adj={v:[v^1<<j for j in range(9) if v^1<<j in sites] for v in sites}
    remaining=set(sites)
    comps=[]
    while remaining:
        comp=[remaining.pop()]
        for u in comp:
            for v in adj[u]:
                if v in remaining:
                    remaining.remove(v)
                    comp.append(v)
        comps.append(comp)
    return adj,comps


def main():
    align=read(HERE/'far-alignments.json.gz')
    ranks=read(HERE/'all-ranks.json.gz')
    a,b=read(PRIOR/'census.json')['fixed']
    short,=read(PRIOR/'maximum-18.json.gz')
    longs=read(PRIOR/'maximum-59.json.gz')
    results={}
    for group,cases in ranks.items():
        extra=[] if group=='none' else list(map(int,group.split('+')))
        fixed_a=([42] if 42 in extra else [])+a
        fixed_b=([193] if 193 in extra else [])+b
        selected=[]
        cutoff=cases[0]['edits']+1
        for case in cases:
            if case['edits']>cutoff:break
            f_id=case['far_id']
            f_mask=int(align[f_id]['far_hex'],16)
            F={256+v for v in range(256) if f_mask>>v&1}
            options=[]
            for l_id in case['long_ids']:
                long=longs[l_id]
                near=set(fixed_a+fixed_b+short+long)
                required={u+256 for p in (short,long) for u in [p[0],p[-1]]}
                ban={v+256 for p in (fixed_a,fixed_b,short,long) for v in p[1:-1]}
                X=F-ban|required|near
                adj,comps=graph(X)
                excess=sum(max(0,len(g)-2) for g in adj.values())
                cycles=sum(map(len,adj.values()))//2-len(X)+len(comps)
                defect=(excess+cycles+len(comps)-1,excess,cycles,len(comps))
                options.append((defect,l_id,sorted(len(c) for c in comps),
                                {u:v for u,v in sorted(adj.items()) if len(v)>2}))
            defect,l_id,sizes,bad=min(options)
            selected.append(dict(far_id=f_id,records=align[f_id]['donors'],long=l_id,
                            mirror_edit_bound=case['edits'],far_size=len(F),
                            excess_degree=defect[1],independent_cycles=defect[2],component_sizes=sizes,
                            branch_neighbours=bad))
        selected.sort(key=lambda r:(r['excess_degree']+r['independent_cycles']+
                        len(r['component_sizes'])-1,r['mirror_edit_bound'],r['far_id']))
        results[group]=selected
        print(group,len(selected),[(r['far_id'],r['long'],r['excess_degree'],
                            r['independent_cycles'],r['component_sizes']) for r in selected[:8]])
    (HERE/'defects.json').write_text(json.dumps(results,indent=1)+'\n')


if __name__=='__main__':main()
