"""Build the native graph from the two fixed components; audit sorted census output."""
import argparse
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[1]/'329-moving-a-return-port/short-return-73.json'


def component(size):
    fixed = json.loads(SOURCE.read_bytes())['fixed_runs']
    stable = fixed['0'] + fixed['6']
    free = {v for v in range(256) if all((v^w).bit_count()>=2 for w in stable)}
    result = []
    while free:
        run = [free.pop()]
        for v in run:
            fresh = {w for w in free if (w^v).bit_count()==1}
            free -= fresh
            run.extend(fresh)
        result.append(sorted(run))
    assert sorted(map(len,result)) == [18,59]
    return next(c for c in result if len(c)==size)


def audit(sites,path):
    starts = {}
    for row in path.read_text().splitlines():
        a,n,count,ordered,*w = map(int,row.split())
        assert a not in starts and w[0]==a and len(w)==n+1 and count>=1
        assert len(w)==len(set(w)) and set(w)<=set(sites)
        assert all(((v^u).bit_count()==1)==(j==i+1)
                   for i,v in enumerate(w) for j,u in enumerate(w) if j>i)
        starts[a]=dict(edges=n,directed_count=count,ordered_paths=ordered,path=w)
    assert sorted(starts)==sites
    best=max(r['edges'] for r in starts.values())
    winners={a:r for a,r in starts.items() if r['edges']==best}
    total=sum(r['directed_count'] for r in winners.values())
    assert total%2==0
    return dict(sites=sites,graph_edges=sum((a^b).bit_count()==1 for a in sites for b in sites if a<b),
                maximum_edges=best,undirected_maximisers=total//2,extremal_starts=sorted(winners),
                ordered_paths=sum(r['ordered_paths'] for r in starts.values()),by_start=starts)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('size',type=int,choices=(18,59))
    parser.add_argument('transcript',type=Path,nargs='?')
    args=parser.parse_args()
    sites=component(args.size)
    if args.transcript is None:
        print(*sites)
    else:
        result=audit(sites,args.transcript)
        (HERE/f'census-{args.size}.json').write_text(json.dumps(result,indent=1)+'\n')
        print(result['maximum_edges'],result['undirected_maximisers'])
