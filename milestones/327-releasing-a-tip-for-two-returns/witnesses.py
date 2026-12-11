"""Reconstruct each saved construction as a labelled induced graph."""
from hashlib import sha256
from itertools import combinations, groupby
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent
cases=json.loads((HERE.parent/'326-rebuilding-two-connectors/geometry/shortened.json').read_bytes())
out={}
for file in sorted(HERE.glob('witness-*.json')):
    record=json.loads(file.read_bytes())
    path=record['vertices']
    n=len(path)
    assert n==record['edges']+1==len(set(path)) and all(0<=v<512 for v in path)
    consecutive={tuple(sorted(pair)) for pair in zip(path,path[1:])}
    unit={(a,b) for a,b in combinations(sorted(path),2) if (a^b).bit_count()==1}
    assert unit==consecutive
    row=cases[str(record['offset'])]['cases'][record['case']]
    groups=[list(g) for _,g in groupby(path,lambda x:x>>8)]
    assert set().union(row['arm'],*row['other_native_runs'])=={v for v in path if v<256}
    assert row['arm'] in groups or row['arm'][::-1] in groups
    assert sum(r in groups[1:-1] or r[::-1] in groups[1:-1] for r in row['other_native_runs'] if len(r)>=3)>=2
    out[file.name]=dict(edges=n-1,distinct=n,pairs=n*(n-1)//2,unit_pairs=len(unit),
                        source_sha256=sha256(file.read_bytes()).hexdigest())
(HERE/'witness-replay.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8',newline='\n')
