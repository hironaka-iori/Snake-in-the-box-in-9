"""Use the exact twelfth-edge-return sources with each adjacent long return."""
from itertools import groupby
from hashlib import sha256
import json
from repair import HERE,G,N,read,solve,checked


def main():
    L=read(G/'maximum-59.json.gz')
    ledger=[]
    for f in sorted(HERE.glob('witness-188-12-35*.json')):
        src=read(f);p=src['vertices'];short=src['short'];F={v for v in p if v>=256}
        rest=set(p)-F-set(src['long'])
        for i in (378,408,563,565):
            long=L[i];near=rest|set(long)
            ports={v+256 for q in (short,long) for v in [q[0],q[-1]]}
            force={v+256 for v in near if sum((u^v).bit_count()==1 for u in near)==2 and v+256 in F}
            # After compulsory omissions allow one further old far vertex to
            # disappear; all new far sites remain available.
            limit=len(force)+1
            paths,meta=solve(near,ports,F,limit,187)
            highest=max((len(q)-1 for q in paths),default=None)
            names=[]
            for q in paths:
                if len(q)-1!=highest: continue
                h=sha256(','.join(map(str,q)).encode()).hexdigest()[:12]
                name=f'exchanged-{len(q)-1}-long{i}-{h}.json'
                if not (HERE/name).exists():
                    (HERE/name).write_text(json.dumps(dict(edges=len(q)-1,vertices=q,
                                long_index=i,extensions=[42],short=short,long=long,
                                provenance=f.name,omitted_far=sorted(F-set(q)),
                                added_far=sorted({u for u in q if u>=256}-F),
                                facet_runs=[list(g) for _,g in groupby(q,lambda v:v>>8)],
                                pairs=checked(q,9)),separators=(',',':'))+'\n')
                names.append(name)
            ledger.append(dict(source=f.name,target_long=i,forced_far=sorted(force),
                               total_deletions_allowed=limit,threshold=187,
                               maximum_if_at_least_threshold=highest,
                               extremal_witnesses=names,**meta))
            print(src['archive_index'],i,limit,highest,len(names),flush=True)
    (HERE/'adjacent-exchanges.json').write_text(json.dumps(ledger,indent=1)+'\n')


if __name__=='__main__':main()
