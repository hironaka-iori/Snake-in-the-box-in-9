"""Enumerate all native occupancies and return ports through the selected arms."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]
PRIOR=M/'322-shortening-the-retained-arm'
sys.path.insert(0,str(PRIOR/'audit'))
from native_return_families import charts,chart_key,pieces,runs,shape


def read(path):
    return json.loads(path.read_bytes())


def save(path,data):
    path.write_text(json.dumps(data,separators=(',',':'))+'\n',encoding='utf-8',newline='\n')


def generate(edges):
    donors={r['donor_index']:r['path'] for r in read(M/'248-rooted-arm-capacity/parents.json')['rows']
            if r['donor_index'] in (30,49,59,69,73)}
    old={k:r['middle'] for k,r in read(M/'282-eight-dimensional-middle-in-the-full-cube/geometry.json').items()}
    old['central91']=read(M/'284-unrestricted-93-edge-middle/decisions.json')['central-91']['core']
    for d,p in donors.items():
        for i in range(len(p)-92):old[f'return92-{d}-{i}']=p[i:i+93]
    patterns={}
    for name,v in old.items():
        patterns.setdefault(len(v),{})[shape(v)]=name
    configs={};windows={}
    for d,p in donors.items():
        for offset in range(len(p)-edges):
            label=f'{d}-{offset}-{edges}'
            files=set();counts=Counter();transfers={}
            for run in runs(tuple(p[offset:offset+edges+1])):
                counts['native_runs']+=1
                proof=next((byword[word] for n,byword in patterns.items() for j in range(len(run)-n+1)
                            if (word:=shape(run[j:j+n])) in byword),None)
                if proof:
                    transfers[shape(run).hex()]=proof
                    continue
                for chart in charts(run,False):
                    counts['raw_charts']+=1
                    a,x,ps=chart_key(chart)
                    h=sha256(bytes(sorted(a+x))).hexdigest()[:24]
                    row=configs.setdefault(h,dict(run=list(a),other=list(x),windows=[],ports={}))
                    assert (tuple(row['run']),tuple(row['other']))==(a,x)
                    if label not in row['windows']:row['windows'].append(label)
                    files.add(h)
                    portkey=','.join(map(str,ps))
                    ends=[v for comp in [a,*pieces(set(x))] for v in
                          ([comp[0]] if len(comp)==1 else [v for v in (comp[0],comp[-1]) if v not in ps])]
                    selected=row['ports'].setdefault(portkey,dict(ports=list(ps),tips=sorted(ends)))
                    assert selected['tips']==sorted(ends)
            windows[label]=dict(masks=sorted(files),counts=counts,transfers=transfers)
    return dict(edges=edges,masks=configs,windows=windows)


if __name__=='__main__':
    e=int(sys.argv[1]) if len(sys.argv)>1 else 91
    d=generate(e);save(HERE/f'geometry-{e}.json',d)
    print('masks',len(d['masks']),'charts',sum(len(r['ports']) for r in d['masks'].values()))
    print('component lengths',Counter(tuple(sorted(len(c) for c in pieces(set(r['other'])))) for r in d['masks'].values()))
    print([(k,len(v['masks'])) for k,v in d['windows'].items() if v['masks']])
