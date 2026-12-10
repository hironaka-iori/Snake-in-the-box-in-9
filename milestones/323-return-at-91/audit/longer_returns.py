"""Find the longest retained intervals allowing four-edge or two separate returns."""
from itertools import combinations,permutations,product
import json
from return_existence import HERE, M, N, bridge, read


def neighbourhood(vertices):
    return set.union(set(vertices),*(N[v] for v in vertices))


def paths(sites,edges):
    partial=[(v,) for v in sorted(sites)]
    for _ in range(edges):
        partial=[p+(w,) for p in partial for w in sorted(N[p[-1]]&sites)
                 if w not in p and not (N[w]&set(p[:-1]))]
    return [p for p in partial if p[0]<p[-1]]


def verified(path):
    assert len(path)==len(set(path)) and all(((u^v).bit_count()==1)==(j==i+1)
        for i,u in enumerate(path) for j,v in enumerate(path) if j>i)
    return dict(edges=len(path)-1,vertices=path)


def weave(a,returns):
    starts=[a[-1]]+[r[-1] for r in returns[:-1]]
    stops=[r[0] for r in returns]
    y=returns[-1][-1]
    native=set(a).union(*returns)
    base=set(range(256))-native-neighbourhood([y])
    count=len(starts)
    for order in permutations(range(count)):
        selected={}
        blocked=set()
        for i in order:
            other=[v for j in range(count) if j!=i for v in [starts[j],stops[j]]]
            allowed=(base|{starts[i],stops[i]})-blocked-neighbourhood(other)-neighbourhood([y])
            p=bridge(starts[i],stops[i],allowed)
            if not p:
                break
            selected[i]=p
            blocked|=neighbourhood(p)
        if len(selected)==count:
            seq=list(a)
            for i,r in enumerate(returns):
                seq.extend(v+256 for v in selected[i])
                seq.extend(r)
            return verified(seq+[y+256])


def realise(main, groups):
    for ordered in permutations(groups):
        for ret in product(*[(r,r[::-1]) for r in ordered]):
            for a in (main,main[::-1]):
                witness=weave(a,ret)
                if witness:
                    return witness


def main():
    cases=read(HERE/'return-existence.json')
    donors={r['donor_index']:r['path'] for r in read(M/'248-rooted-arm-capacity/parents.json')['rows']}
    summaries={}
    for label,row in cases.items():
        d,i,e=map(int,label.split('-'))
        core=donors[d][i:i+e+1]
        holes=set(row['uncontacted'])
        triples=paths(holes,2)
        pairs=[(r,s) for r,s in combinations(triples,2) if not neighbourhood(r)&set(s)]
        elongated=paths(holes,4)
        out=dict(four_edge_candidates=len(elongated),two_return_candidates=len(pairs))
        if e>=90 and elongated:
            out['four_edge_witness']=next((p for r in elongated if (p:=realise(core,[r]))),None)
        if pairs:
            out['two_return_witness']=next((p for rs in pairs if (p:=realise(core,rs))),None)
        summaries[label]=out
    (HERE/'longer-returns.json').write_text(json.dumps(summaries,separators=(',',':'))+'\n',
                                            encoding='utf8',newline='\n')
    for e in (89,90,91):
        group=[r for k,r in summaries.items() if k.endswith('-'+str(e))]
        print(e,'four/two candidates, actual witnesses',
              *(sum(bool(r.get(k)) for r in group) for k in
                ('four_edge_candidates','two_return_candidates','four_edge_witness','two_return_witness')))


if __name__=='__main__':
    main()
