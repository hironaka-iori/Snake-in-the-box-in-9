"""Exact high-length endpoint and terminal-arm move graph up to cube symmetry."""
from pathlib import Path
from tempfile import TemporaryDirectory
import collections,gzip,json,subprocess,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'313-three-coordinate-intervals/ports'))
from ports import CSC,checked,source,key
def encode(p):return ''.join(chr(i+97) for i in key(p))
def decode(w):
    p=[0]
    for c in w:p.append(p[-1]^(1<<(ord(c)-97)))
    return p
def main(bank,floor,limit):
    m=HERE.parent
    n=9;goal=192
    records=source('records',0,131)[2];near=source('near190',0,1042)[2];archive=set(map(encode,records+near))
    if bank=='recovered':
        paths=[r['path'] for f in (m/'315-rebuilding-inverse-donors/search').glob('ends-*.json') for r in json.loads(f.read_bytes())['improvements']]
    elif bank=='harvest':
        paths=[r['vertices'] for f in HERE.glob('seeds-*.json') for r in json.loads(f.read_bytes())['paths']]
    elif bank=='five':
        n=5;goal=14
        paths=[json.loads((m/'314-releasing-an-arm-vertex/search/five-0-46-port.json').read_bytes())['improvements'][-1]['vertices']]
    elif bank=='large-family':paths=records[:127]
    elif bank=='small-family':paths=records[127:]
    elif bank=='records':paths=records
    elif bank=='bank':paths=records+near
    elif bank=='eight':
        n=8;goal=99;paths=[r['path'] for r in json.loads((m/'248-rooted-arm-capacity/parents.json').read_bytes())['rows'] if r['edges']==98]
    else:raise ValueError(bank)
    with TemporaryDirectory() as tmp:
        t=Path(tmp);inp=t/'input';out=t/'ledger';exe=t/'move.exe'
        inp.write_text('\n'.join(','.join(map(str,p)) for p in paths))
        subprocess.run([CSC,'/nologo','/optimize+',f'/out:{exe}',HERE/'Regrow.cs'],check=True)
        totals=subprocess.check_output(list(map(str,[exe,inp,out,n,floor,goal,limit])),text=True).split()
        record_id={encode(p):i for i,p in enumerate(records)}
        recovered=[];counts=collections.Counter();outside=collections.Counter();examples={};number=0
        with out.open() as f:
            for line in f:
                parent,move,w=line.split();e=len(w);counts[e]+=1;number+=1
                if n==9 and e==191 and w in record_id:recovered.append(record_id[w])
                if n==9 and e>=190 and w not in archive:
                    outside[e]+=1
                    if e not in examples:examples[e]=decode(w);checked(examples[e],n)
                if n==9 and e>191:
                    checked(decode(w),n);(HERE/'longer-snake.json').write_text(json.dumps(dict(vertices=decode(w),edges=e))+'\n')
        assert number==int(totals[0])
        stem=f'{bank}-floor{floor}-limit{limit}'
        with out.open('rb') as f:(HERE/(stem+'.txt.gz')).write_bytes(gzip.compress(f.read(),mtime=0))
        data=dict(bank=bank,dimension=n,initial_shapes=len(set(encode(p) for p in paths if len(p)>floor)),
                  floor=floor,goal=goal,limit=limit,visited=int(totals[1]),pivots=int(totals[2]),extensions=int(totals[3]),trims=int(totals[4]),
                  archived_records=sorted(recovered),capped=totals[5]=='True',found=totals[6]=='True',counts=dict(sorted(counts.items())),outside=dict(outside),examples=examples)
        (HERE/(stem+'.json')).write_text(json.dumps(data,separators=(',',':'))+'\n');print(data|{'examples':list(examples),'archived_records':len(recovered)})
if __name__=='__main__':main(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
