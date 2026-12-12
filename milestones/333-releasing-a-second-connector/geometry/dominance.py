"""Find disjunctions of native transfers by testing the necessary opposite sites."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
import json
from spaces import HERE,N,base_group,images,mask,spaces,verts

NN=[mask(n) for n in N]

def minimal(clauses):
    ordered=sorted(set(clauses),key=lambda c:(c.bit_count(),c))
    result=[]
    for c in ordered:
        if not any(d&c==d for d in result):
            result.append(c)
    return result

def blocker(row,clauses):
    clauses=minimal(clauses)
    pairs=row['pairs']
    tips=set().union(*pairs)
    forced=mask(pairs[2]+pairs[3])
    @lru_cache(None)
    def possible(selected):
        # A subset of a path is a linear forest. Contract the interiors of the
        # four fixed native runs, whose remaining incident edges are crossings.
        far=list(verts(selected))
        adj={v:set(verts(NN[v]&selected)) for v in far}
        for j,p in enumerate(pairs):
            k=256+j
            adj[k]=set(p)&adj.keys()
            for v in adj[k]:
                adj[v].add(k)
        if any(len(ns)>2 for ns in adj.values()):
            return False
        leaves=[v for v in adj if len(adj[v])<=1]
        for v in leaves:
            for w in adj[v]:
                adj[w].remove(v)
                if len(adj[w])==1:
                    leaves.append(w)
            adj[v].clear()
        return not any(adj.values())
    def visit(chosen):
        if not possible(chosen|forced):
            return None
        c=next((c for c in clauses if not c&chosen),None)
        if c is None:
            return chosen
        for v in verts(c):
            found=visit(chosen|(1<<v))
            if found is not None:
                return found
        return None
    return visit(0)

def comparison(rows,group):
    options=defaultdict(dict)
    for r,s,k,u in images(rows,group):
        i,j=r['i'],s['i']
        if i==j:
            continue
        t=group[k]['table']
        disallowed=u&s['forbidden']
        gate=mask(v for v in verts(r['U']) if disallowed>>t[v]&1)
        options[i][(j,k)]=gate
    return options

def main():
    rows=spaces()
    group=base_group(rows[0]['pairs'])
    options=comparison(rows,group)
    keys={r['i'] for r in rows}
    cert={378:187,383:191,408:187,563:187,565:187}
    serial={};individually=[]
    for i,r in enumerate(rows):
        small={key:c for key,c in options[i].items() if key[0] in cert}
        if small:
            serial[i]=[dict(target=j,map=k,upper=cert[j],gate=[256+v for v in verts(c)])
                       for (j,k),c in sorted(small.items())]
        if options[i] and blocker(r,options[i].values()) is None:
            individually.append(i)
    # Eliminate placements in a fixed order. Each inference may rely only on
    # placements still retained, so the recorded elimination order is acyclic.
    steps=[]
    for i in sorted(individually,key=lambda i:(rows[i]['old'],i in cert,i)):
        if i in cert:
            continue
        small={key:c for key,c in options[i].items() if key[0] in keys}
        if blocker(rows[i],small.values()) is not None:
            continue
        for key in sorted(small,key=lambda q:(-small[q].bit_count(),q)):
            reduced={k:c for k,c in small.items() if k!=key}
            if blocker(rows[i],reduced.values()) is None:
                small=reduced
        keys.remove(i)
        steps.append(dict(i=i,transfers=[dict(target=j,map=k,gate=[v+256 for v in verts(c)])
                                   for (j,k),c in small.items()]))
    outsiders={r['i'] for r in rows if not r['old']}
    singles={i:{j:(k,next(verts(c))+256) for (j,k),c in options[i].items()
                if j in outsiders and c.bit_count()==1} for i in outsiders}
    assert all(i in singles[j] for i,edges in singles.items() for j in edges)
    completed=set(cert)
    order=[]
    while completed!=outsiders:
        i=min(outsiders-completed,key=lambda j:(-len(set(singles[j])&completed),j))
        earlier=sorted(set(singles[i])&completed)
        order.append(dict(i=i,prior_targets=earlier,
             required_far=[singles[i][j][1] for j in earlier],
             coordinate_maps=[singles[i][j][0] for j in earlier]))
        completed.add(i)
    report=dict(one_gate_to_certified_target=serial,individually_dominated=individually,
        collectively_removed=steps,remaining=sorted(keys),singleton_directed_edges=sum(map(len,singles.values())),
        outsiders_with_singleton_neighbour=sum(bool(g) for g in singles.values()),
        initial_upper_bounds=cert,conditional_order_for_510_outsiders=order)
    (HERE/'dominance.json').write_text(json.dumps(report,indent=2)+'\n')
    print('individually',len(individually),'jointly',len(steps),'outside',
          sum(not rows[s['i']]['old'] for s in steps),'remaining',len(keys),
          'one-site',[(i,v['target'],v['gate']) for i,ls in serial.items() for v in ls
                      if len(v['gate'])==1])

if __name__=='__main__':
    main()
