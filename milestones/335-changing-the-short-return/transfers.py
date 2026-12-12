"""Change only the long run of the 188-edge construction, then compare archive shapes."""
from pathlib import Path
from itertools import groupby
from hashlib import sha256
import json
import gzip

HERE=Path(__file__).resolve().parent
M=HERE.parent
catalogue=json.load(gzip.open(M/'331-rebuilding-the-longer-return/maximum-59.json.gz'))
def word(p):
    labels={}
    return bytes(labels.setdefault(x^y,len(labels)) for x,y in zip(p,p[1:]))


def shape(p):
    return min(word(p),word(p[::-1]))


def check(p):
    assert len(p)==189 and len(set(p))==189 and min(p)>=0 and max(p)<512
    assert all(((x^p[j]).bit_count()==1)==(j==i+1)
               for i,x in enumerate(p) for j in range(i+1,len(p)))


def exchange(parent):
    data=json.loads((HERE/parent).read_bytes())
    path=data['vertices']
    index=data['long_index']
    check(path)
    a=path.index(122)
    b=path.index(75)
    assert path[a:b+1]==catalogue[index][::-1]
    far={v for v in path if v>=256}
    trials=[]
    for i,run in enumerate(catalogue):
        if (run[0],run[-1])!=(75,122):
            continue
        collision=sorted(far.intersection(256+v for v in run[1:-1]))
        entry=dict(long_index=i,forbidden_mirrors=collision)
        if not collision:
            candidate=path[:a]+run[::-1]+path[b+1:]
            check(candidate)
            key=sha256(','.join(map(str,candidate)).encode('ascii')).hexdigest()[:12]
            file='witness-188-'+key+'.json'
            if not (HERE/file).exists():
                doc=dict(edges=188,vertices=candidate,long_index=i,short_index=10,
                         extensions=[42],choice_index=11*i+10,source=parent)
                (HERE/file).write_text(json.dumps(doc,separators=(',',':'))+'\n')
            entry.update(file=file,deleted=sorted(set(path)-set(candidate)),
                         inserted=sorted(set(candidate)-set(path)))
        trials.append(entry)
    segments=[list(g) for _,g in groupby(path,key=lambda v:v>=256)]
    return dict(parent=parent,segments=[[s[0],s[-1],len(s)-1] for s in segments],trials=trials)


sources=[exchange(name) for name in ('witness-188-4709be5e3fd3.json','witness-188-009cd0916ad8.json')]
shapes={}
for f in sorted(HERE.glob('witness-188-*.json')):
    p=json.loads(f.read_bytes())['vertices']
    check(p)
    shapes.setdefault(shape(p),[]).append(f.name)
matched=[]
with gzip.open(M/'300-recutting-188/audit/exact-188.jsonl.gz','rt') as stream:
    for count,line in enumerate(stream,1):
        code=shape(json.loads(line)['path'])
        if code in shapes:
            matched.append([count-1,shapes[code]])
summary=dict(sources=sources,archive_rows=count,shapes=list(shapes.values()),matches=matched)
(HERE/'transfers.json').write_text(json.dumps(summary,indent=2)+'\n')
for source in sources:
    print([(t['long_index'],t.get('file'),t['forbidden_mirrors']) for t in source['trials']])
print(len(shapes),count,matched)
