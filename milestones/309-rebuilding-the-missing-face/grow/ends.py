"""Enumerate unrestricted tails around a literal donor interval with all face vertices required."""
from search309 import HERE,M,CSC,verify,masks,word
from tempfile import TemporaryDirectory
from pathlib import Path
import json,subprocess,argparse
from hashlib import sha256

def main(a):
    donors={}
    for f in sorted(HERE.glob('batch-*.json')):
        for r in json.loads(f.read_bytes())['chain']:
            if r['edges']>=a.min_length:donors[word(r['vertices'])]=r['vertices']
    for f in sorted(HERE.glob('*-normalised.json')):
        for r in json.loads(f.read_bytes())['entries']:
            if r['edges']>=a.min_length:donors[word(r['vertices'])]=r['vertices']
    sorted_q=sorted(donors.values(),key=lambda q:-len(q))[:a.take]
    assert sorted_q
    ref=M/'308-rebuilding-two-arms/arms/Exterior.cs'
    with TemporaryDirectory() as raw:
        p=Path(raw);ex=p/'ends.exe';bank=p/'bank';out=p/'result'
        bank.write_text('\n'.join(','.join(map(str,q)) for q in sorted_q),encoding='ascii')
        subprocess.run([CSC,'/nologo','/optimize+',f'/out:{ex}',HERE/'Ends.cs',ref],check=True)
        initial=len(sorted_q[0])-1
        subprocess.run(list(map(str,[ex,bank,out,a.core,a.step,a.cap,initial])),check=True)
        rows=[];caps=[];orb=masks()
        for l in out.read_text().splitlines():
            tag,*r=l.split()
            if tag=='TOTAL':stats=list(map(int,r));continue
            if tag=='CAP':caps.append(list(map(int,r)));continue
            i,j,left,right=map(int,r[:4]);q=list(map(int,r[4].split(',')));verify(q,9,False)
            assert q[left:left+a.core+1]==sorted_q[i][j:j+a.core+1] and len(q)==a.core+1+left+right
            mask=sum(1<<v for v in q if v<32);assert mask in orb and mask==sum(1<<v for v in sorted_q[i] if v<32)
            rows.append(dict(edges=len(q)-1,vertices=q,donor=i,offset=j,free=[left,right],mask=mask))
        name=f'ends-{a.core}-s{a.step}-n{len(sorted_q)}-initial{initial}-cap{a.cap}'
        result=dict(core=a.core,step=a.step,cap=a.cap,initial=initial,min_length=a.min_length,
          source_sha256=[sha256(f.read_bytes()).hexdigest() for f in [HERE/'Ends.cs',ref]],donors=[word(q).hex() for q in sorted_q],
          initial_capped_charts=caps,totals=stats,complete=stats[2]==0,entries=rows)
        (HERE/(name+'.json')).write_text(json.dumps(result,separators=(',',':'))+'\n',encoding='ascii')
        if stats[-1]>=192:(HERE.parent/'longer-snake.json').write_text(json.dumps(rows[-1])+'\n')
        print(name,stats)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('core',type=int);p.add_argument('--step',type=int,default=1);p.add_argument('--take',type=int,default=5)
    p.add_argument('--min-length',type=int,default=165);p.add_argument('--cap',type=int,default=1000000);main(p.parse_args())
