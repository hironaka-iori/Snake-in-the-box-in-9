"""Check ordered constructions against all vertex pairs and the labelled native requirements."""
from itertools import groupby
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent
ROUND=HERE.parent


def check(path,declared,families):
    n=len(path)
    if declared!=n-1 or len(set(path))!=n or any(not 0<=v<512 for v in path):
        raise ValueError('Length, vertex range or distinctness failed')
    adjacent=sum((u^v).bit_count()==1 for i,u in enumerate(path) for v in path[i+1:])
    if adjacent!=n-1 or any((u^v).bit_count()!=1 for u,v in zip(path,path[1:])):
        raise ValueError('Pairwise adjacency failed')
    native={u for u in path if u<256}
    greens={u for u in native if u+256 in path}
    parts=[list(g) for _,g in groupby(path, lambda v:v>>8)]
    hits=[]
    for label,family in families.items():
        original={u for u in family['ordered_vertices'] if u<256}
        for i,m in enumerate(family['moves']):
            if native!=(original-{m['removed']}|{m['added']}) or not set(m['new_ports'])<=greens:
                continue
            component=m['replacement']
            assert component in parts[1:-1] or component[::-1] in parts[1:-1]
            hits.append(f'{label}/{i}')
    if not hits:
        raise ValueError('No matching two-port family')
    return dict(edges=declared,distinct_vertices=n,unordered_pairs=n*(n-1)//2,
                adjacent_pairs=adjacent,native_occupation=len(native),crossings=len(greens),families=hits)


def main():
    families=json.loads((ROUND/'geometry/catalogue.json').read_bytes())
    paths={p.name:json.loads(p.read_bytes()) for p in sorted(ROUND.glob('witness*.json'))}
    archive=json.loads((HERE/'archive-matches.json').read_bytes())
    for label,row in archive['witnesses'].items():
        paths['archive/'+label]=row
    receipts={label:check(row['vertices'],row['edges'],families) for label,row in paths.items()}
    for ledger in sorted(ROUND.glob('decisions-*.json')):
        for row in json.loads(ledger.read_bytes()):
            if row['status']!='witness':
                continue
            path=paths[row['file']]['vertices']
            assert len(path)-1>=row['minimum'] and not set(row['banned'])&set(path)
            assert set(row['pins'])|set(row['required'])<=set(path)
            assert f"{row['parent']}/{row['move']}" in receipts[row['file']]['families']
    (HERE/'witnesses.json').write_text(json.dumps(receipts,indent=2)+'\n',encoding='ascii')
    print(len(receipts),'verified',max(r['edges'] for r in receipts.values()))


if __name__=='__main__':
    main()
