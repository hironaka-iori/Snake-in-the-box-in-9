"""Compute the exact first length for two separate returns through each 89-edge window."""
from itertools import combinations, permutations, product
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
OLD = HERE.parent/'323-return-at-91'
sys.path.insert(0,str(OLD/'native'))
from geometry import M, runs, read, save
sys.path.insert(0,str(OLD/'audit'))
from longer_returns import N, bridge, neighbourhood, paths, verified

def linear_paths(a, b, available, maximum):
    if a not in available or b not in available:
        return
    path = [a]
    def step():
        v = path[-1]
        if v == b:
            yield list(path)
        elif len(path)-1+(v^b).bit_count()<=maximum:
            for w in sorted(N[v] & available):
                if w in path or N[w].intersection(path[:-1]):
                    continue
                if len(path)+(w^b).bit_count()>maximum:
                    continue
                path.append(w)
                yield from step()
                path.pop()
    yield from step()

def examine(label, core, witness):
    best = witness['vertices']
    counts = dict(main_runs=0,ordered_arrangements=0,first_connectors=0)
    geometries = set()
    for main in runs(tuple(core)):
        counts['main_runs'] += 1
        holes = set(range(256))-neighbourhood(main)
        possible = []
        for length in range(2,len(holes)):
            choices = paths(holes,length)
            if not choices:
                break
            possible += choices
        for r,s in combinations(possible,2):
            if set(r)&neighbourhood(s):
                continue
            geometries.add((tuple(main),tuple(r),tuple(s)))
            for order in ((r,main,s),(main,r,s),(main,s,r)):
                for x,y,z in product(*[(p,p[::-1]) for p in order]):
                    counts['ordered_arrangements'] += 1
                    c=[list(x),list(y),list(z)]
                    terminal_main = (order[0] is main)
                    stubs = ([z[-1]] if terminal_main else [x[0],z[-1]])
                    crossing_edges = 4+len(stubs)
                    fixed_length = sum(len(p)-1 for p in c)+crossing_edges
                    a,b,u,v = x[-1],y[0],y[-1],z[0]
                    limit = len(best)-2-fixed_length
                    if (a^b).bit_count()+(u^v).bit_count()>limit:
                        continue
                    native = set().union(*c)
                    base = set(range(256))-native-neighbourhood(stubs)
                    allowed1 = (base|{a,b})-neighbourhood([u,v])-neighbourhood(stubs)
                    allowed2 = (base|{u,v})-neighbourhood([a,b])-neighbourhood(stubs)
                    for first in linear_paths(a,b,allowed1,limit-(u^v).bit_count()):
                        counts['first_connectors'] += 1
                        second = bridge(u,v,allowed2-neighbourhood(first))
                        if not second:
                            continue
                        length = fixed_length+len(first)+len(second)-2
                        if length>=len(best)-1:
                            continue
                        seq = ([] if terminal_main else [x[0]+256])+list(x)
                        seq += [i+256 for i in first]+list(y)+[i+256 for i in second]+list(z)+[z[-1]+256]
                        assert verified(seq)['edges']==length
                        best=seq
    assert len(best)-1<=(len(core)-1)+19
    return dict(label=label,minimum_edges=len(best)-1,vertices=best,
                two_run_geometries=len(geometries),**counts)

def main():
    donors={r['donor_index']:r['path'] for r in read(M/'248-rooted-arm-capacity/parents.json')['rows']}
    examples=read(OLD/'audit/longer-returns.json')
    ledger={}
    for label,row in examples.items():
        if not row.get('two_return_witness'):
            continue
        d,i,e=map(int,label.split('-'))
        result=examine(label,donors[d][i:i+e+1],row['two_return_witness'])
        ledger[label]=result
        print(label,result['minimum_edges'],result['two_run_geometries'],flush=True)
        save(HERE/'shortest-double.json',ledger)

if __name__=='__main__':
    main()
