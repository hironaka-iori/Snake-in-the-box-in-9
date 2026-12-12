"""Check all sixteen high Q6 completion counts against the complete 24--26 bank."""
from itertools import groupby
import json
from seven_choices import HERE,aligned,inputs


def main():
    source=json.loads((HERE/'q6.json').read_bytes())
    census=json.loads((HERE/'q6-all-returns.json').read_bytes())
    axis=source['axis'];side=source['side'];fixed={frozenset(g) for g in source['other_native']}
    groups=[list(g) for _,g in groupby(source['before'],lambda v:v>>axis&1)]
    anchor=next(g for g in groups if set((1,13))<=set(g) and frozenset(g) in fixed)
    options={frozenset(r['return_path']):[] for r in census}
    sources,targets=inputs(6)
    for name,p in list(sources.values())+list(targets.values()):
        for q in aligned(p,anchor,axis,6):
            parts=[list(g) for _,g in groupby(q,lambda v:v>>axis&1)]
            near={frozenset(g) for g in parts if g[0]>>axis&1==side}
            if len(near)!=len(fixed)+1 or not fixed<=near:continue
            change,=near-fixed
            if change in options and change in {frozenset(g) for g in parts[1:-1]}:
                options[change].append((len(q)-1,frozenset(q)))
    replay=[]
    for r in census:
        models=set(options[frozenset(r['return_path'])])
        max_seen=max((e for e,s in models),default=-1)
        count=sum(e==max_seen for e,s in models)
        assert r['maximum']==max_seen and count==r['optimal_count']
        replay.append(dict(return_path=r['return_path'],best_in_24_to_26=max_seen,supports_at_best=count))
    (HERE/'q6-archive-replay.json').write_text(json.dumps(replay,indent=1)+'\n')
    print(len(replay))


if __name__=='__main__':main()
