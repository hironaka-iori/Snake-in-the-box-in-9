"""Check every unordered pair directly, independently of the construction search."""
from hashlib import sha256
from itertools import groupby
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
M = HERE.parents[1]


def check(source, record, core):
    path = record['vertices']
    n = len(path)
    assert n-1 == record.get('edges',n-1)
    assert all(type(v) is int and 0 <= v < 512 for v in path)
    assert len(set(path)) == n
    adjacent_count = 0
    for j,b in enumerate(path):
        for i in range(j):
            difference = (path[i]^b).bit_count()
            if (difference == 1) != (j == i+1):
                raise ValueError((source,i,j,path[i],b,difference))
            adjacent_count += difference == 1
    runs = [list(g) for _,g in groupby(path,lambda x:x>>8)]
    native = [p for p in runs if p[0]<256]
    main, = [p for p in native if p == core or p[::-1] == core]
    short = [p for p in native if len(p)>=3 and p!=main]
    assert len(short)==2 and all(p in runs[1:-1] for p in short)
    wanted = {frozenset([45,47,63])}
    alternative = {frozenset(q) for q in ([36,52,60],[52,60,56],[36,52,60,56])}
    shapes = {frozenset(p) for p in short}
    assert wanted <= shapes and len(shapes & alternative) == 1
    assert all(p==main or p in short or p==[42] for p in native)
    return dict(source=source.relative_to(M.parent).as_posix(),sha256=sha256(source.read_bytes()).hexdigest(),
                edges=n-1,distinct=n,unordered_pairs=n*(n-1)//2,distance_one_pairs=adjacent_count,
                crossings=len(runs)-1,horizontal_run_edges=[len(p)-1 for p in runs],
                native_run_ends=[[p[0],p[-1]] for p in native],native_returns=short)


def main():
    source=M/'248-rooted-arm-capacity/parents.json'
    core=next(r['path'][:90] for r in json.loads(source.read_bytes())['rows'] if r['donor_index']==59)
    baseline=M/'324-maximising-a-returning-arm/two-return-constructions.json'
    records=[check(baseline,json.loads(baseline.read_bytes())['59-0-89'],core)]
    for source in sorted(HERE.parent.glob('witness*.json')):
        records.append(check(source,json.loads(source.read_bytes()),core))
    (HERE/'witness-checks.json').write_text(json.dumps(records,indent=2)+'\n',encoding='utf8',newline='\n')
    for r in records:
        print(r['source'],r['edges'],r['distinct'],r['unordered_pairs'])


if __name__=='__main__':
    main()
