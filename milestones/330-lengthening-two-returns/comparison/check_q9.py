"""Verify current constructions and recover each source placement from its archive."""
from collections import Counter
import csv
from hashlib import sha256
from itertools import groupby
import gzip
import io
import json
from pathlib import Path
from zipfile import ZipFile

HERE=Path(__file__).resolve().parent
ROUND=HERE.parent
M=ROUND.parent
PREVIOUS=M/'329-moving-a-return-port'
DATA=json.loads(gzip.decompress((PREVIOUS/'geometry/iterations/records-any.json.gz').read_bytes()))
SHORT=json.loads((PREVIOUS/'short-return-73.json').read_bytes())['groups']['13'][0]['vertices']


def native(state):
    runs={int(k):set(v) for k,v in DATA['root_native_runs'].items()}
    ancestry=[]
    while state:
        step=DATA['states'][state]
        ancestry.append(step)
        state=step['parent']
    for step in reversed(ancestry):
        sites=runs[step['run_index']]
        sites.remove(step['removed'])
        sites.add(step['added'])
    runs[4]=set(SHORT)
    return runs


def checked(path,state,extra=(),missing=()):
    assert len(path)==len(set(path)) and all(type(v)==int and 0<=v<512 for v in path)
    for j,u in enumerate(path):
        for i,v in enumerate(path[:j]):
            assert ((u^v).bit_count()==1)==(j-i==1)
    parts=native(state)
    sites=set().union(*parts.values())
    tips={u for i in (2,4) for u in parts[i] if
          sum((u^v).bit_count()==1 for v in parts[i])==1}
    assert len(tips)==4
    selected=set(path)
    assert {v for v in path if v<256}==sites|set(extra)
    assert set(extra).isdisjoint(sites)
    assert {u+256 for u in tips}-selected==set(missing)
    components=[list(q) for _,q in groupby(path,lambda v:v//256)]
    if not extra and not missing:
        occupied=[r for i,r in enumerate(components) if r[0]<256]
        assert {frozenset(r) for r in occupied}=={frozenset(r) for r in parts.values()}
        for i in (2,4):
            assert any(set(r)==parts[i] for r in components[1:-1])
    return dict(edges=len(path)-1,pairs=len(path)*(len(path)-1)//2,state=state,
                horizontal_edges=[len(r)-1 for r in components],extra_native=sorted(extra),
                missing_mirrors=sorted(missing),fixed_native=len(sites),tips=sorted(tips),
                ordered_sha256=sha256(bytes().join(v.to_bytes(2,'little') for v in path)).hexdigest())


def main():
    receipt={}
    source=ROUND/'sources/short-return-donors.json'
    if source.exists():
        data=json.loads(source.read_bytes())
        records=json.loads((M.parent/'work/bank9.json').read_bytes())
        with ZipFile(M.parent/'work/record_snakes.csv.zip') as z:
            near=list(csv.DictReader(io.StringIO(z.read('snakes_dim9_190.csv').decode())))
        for bank,g in data.items():
            for j,row in enumerate(g['all_99_site_matches']):
                index=row['archive_index']
                raw=(records[index]['vertex_sequence'] if bank=='records'
                     else list(map(int,near[index]['vertices'].split())))
                axes=row['axis_images']
                assert sorted(axes)==list(range(9))
                placed=[row['translation']^sum(1<<axes[i] for i in range(9) if (v>>i)&1) for v in raw]
                assert placed==row['path']
                r=checked(placed,row['long_representative'],row['extra_native'],row['missing_mirrors'])
                receipt[f'{bank}/{index}/placement-{j}']=r
    for path in sorted(ROUND.glob('witness-*.json')):
        data=json.loads(path.read_bytes())
        if 'representative' not in data or 'vertices' not in data:
            continue
        r=checked(data['vertices'],data['representative'])
        assert r['edges']==data['edges']
        receipt[str(path.relative_to(ROUND)).replace('\\','/')]=r
    source_191=ROUND/'sources/return-witness-191-18.json'
    source_189=ROUND/'sources/return-witness-189.json'
    if source_189.exists():
        parent=json.loads(source_191.read_bytes())
        child=json.loads(source_189.read_bytes())
        p=parent['vertices']
        assert p==data_if_placed(source,18)
        original=[34,42,298,362,354]
        shortcut=[34,290,354]
        j=p.index(original[0])
        assert p[j:j+len(original)]==original
        assert p[:j]+shortcut+p[j+len(original):]==child['vertices']
        for f,d,extra in [(source_191,parent,[42]),(source_189,child,[])]:
            r=checked(d['vertices'],d['designated_long_representative'],extra)
            assert r['edges']==d['edges']
            receipt['sources/'+f.name]=r
    (HERE/'q9-witness-replay.json').write_text(json.dumps(receipt,indent=1)+'\n')
    print(Counter((r['edges'],len(r['extra_native'])) for r in receipt.values()))


def data_if_placed(source,index):
    return next(r['path'] for r in json.loads(source.read_bytes())['records']['all_99_site_matches']
                if r['archive_index']==index)


if __name__=='__main__':
    main()
