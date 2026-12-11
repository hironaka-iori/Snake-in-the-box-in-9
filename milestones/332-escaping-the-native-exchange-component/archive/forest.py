"""Necessary full-facet crossing and component conditions for two returns of any lengths."""
from collections import Counter
from itertools import combinations,product
import json
from placements import HERE,PRIOR,read
from defects import graph
from rank import labels


def forest_labels(F):
    adj,components=graph(F)
    assert all(len(x)<=2 for x in adj.values()) and all(any(len(adj[v])<2 for v in c) for c in components)
    return {v:len(w) for v,w in adj.items()},{u:i for i,c in enumerate(components) for u in c},len(components)


def possible(F,geom,a,b,regions):
    if F&set(a[1:-1]+b[1:-1]):
        return 'fixed mirror',[]
    degree,label,k=geom
    ends=[{run[0],run[-1]}&F for run in (a,b)]
    if not all(ends) or any(degree[v]>1 for s in ends for v in s):
        return 'fixed port',[]
    edges=[(i,4+label[v]) for i,s in enumerate(ends) for v in s]
    if k!=len(edges)+1:
        return 'component count',[]
    options=[[p for p in combinations(sorted(s&F),2) if all(degree[v]<2 for v in p)
                and label[p[0]]!=label[p[1]]] for s in regions]
    valid=[]
    for pair in product(*options):
        links=edges+[(2+j,4+label[v]) for j,p in enumerate(pair) for v in p]
        reachable={0}
        for _ in range(len(links)):
            for u,v in links:
                if u in reachable:reachable.add(v)
                if v in reachable:reachable.add(u)
        if len(reachable)==4+k:
            valid.append(pair)
    return ('eligible' if valid else 'return port tree'),valid


def main():
    rows=read(HERE/'far-alignments.json.gz')
    all_F=[set(labels(int(r['far_hex'],16))) for r in rows]
    forests=[forest_labels(F) for F in all_F]
    fixed=read(PRIOR/'census.json')
    a,b=fixed['fixed']
    results={}
    for extra in ([],[42],[193],[42,193]):
        name='none' if not extra else '+'.join(map(str,extra))
        aa=([42] if 42 in extra else [])+a
        bb=([193] if 193 in extra else [])+b
        forbidden={w for v in extra for w in [v]+[v^(1<<j) for j in range(8)]}
        regions=[set(row['sites'])-forbidden for row in fixed['regions']]
        counts=Counter()
        survivors=[]
        for j,(F,state) in enumerate(zip(all_F,forests)):
            if len(F)+len(aa)+len(bb)+14+36<193:
                counts['cardinality']+=1
                continue
            where,pairs=possible(F,state,aa,bb,regions)
            counts[where]+=1
            if pairs:
                survivors.append(dict(far_id=j,far_size=len(F),port_pairs=pairs))
        print(name,counts,len(survivors),[r['far_id'] for r in survivors[:12]],flush=True)
        results[name]=dict(screen_counts=counts,survivors=survivors)
    (HERE/'forest-192.json').write_text(json.dumps(results,separators=(',',':'))+'\n')


if __name__=='__main__':main()
