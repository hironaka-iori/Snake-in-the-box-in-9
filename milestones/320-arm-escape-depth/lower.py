"""Explore exactly the new end trims and all their descendants at the next floor."""
from collections import Counter
import gzip,json,subprocess,sys,tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'319-regrowing-reconstructed-arms'))
from regrow import checked,encode,decode,CSC,source
def main(start,limit):
    source_json=Path(start).resolve()
    previous=json.loads(source_json.read_bytes())
    if previous['found']:
        raise ValueError('The higher-floor ledger is not closed.')
    resume_at=-1
    if previous['capped']:
        old_start=previous.get('resume_at',-1)
        resume_at=(old_start if old_start>=0 else previous['inherited'])+previous['visited_new']-1
    floor=previous['floor']-(resume_at<0)
    n=previous['dimension'];bank=previous['bank'];goal=previous['goal']
    prefix=f'{bank}-floor{floor}-incremental'+(f'-resume{limit}' if resume_at>=0 else '')
    old=source_json.with_suffix('.txt.gz');ledger=HERE/(prefix+'.txt.gz')
    with tempfile.TemporaryDirectory() as raw:
        exe=Path(raw)/'boundary.exe'
        subprocess.run([CSC,'/nologo','/optimize+',f'/out:{exe}',HERE/'Boundary.cs'],check=True)
        totals=subprocess.check_output(list(map(str,[exe,old,ledger,n,floor,goal,limit,resume_at])),text=True).split()
    counts=Counter();new=Counter();examples={}
    records=source('records',0,131)[2] if n==9 else []
    near=source('near190',0,1042)[2] if n==9 else []
    archive=set(map(encode,records+near))
    inherited=int(totals[1])
    assert inherited==sum(previous['counts'].values())
    with gzip.open(ledger,'rt') as stream:
        for i,line in enumerate(stream):
            _,_,word=line.split();length=len(word);counts[length]+=1
            if n==9 and length>=190 and word not in archive:
                new[length]+=1
                if length not in examples:
                    p=decode(word);checked(p,n);examples[length]=dict(index=i,vertices=p)
                    if length>=192:(HERE/'longer-snake.json').write_text(json.dumps(examples[length])+'\n')
    assert sum(counts.values())==int(totals[0])
    data=dict(bank=bank,floor=floor,dimension=n,goal=goal,limit=limit,
              initial_shapes=previous['initial_shapes'],source=source_json.name,inherited=inherited,
              resume_at=resume_at,visited_new=int(totals[2]),pivots_new=int(totals[3]),extensions_new=int(totals[4]),trims_with_boundary=int(totals[5]),
              capped=totals[6]=='True',found=totals[7]=='True',counts=dict(sorted(counts.items())),outside=dict(new),examples=examples)
    (HERE/(prefix+'.json')).write_text(json.dumps(data,separators=(',',':'))+'\n')
    print(data|{'examples':list(examples)},flush=True)
if __name__=='__main__':main(sys.argv[1],int(sys.argv[2]))
