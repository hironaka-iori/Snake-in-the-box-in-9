"""Search induced paths retaining every intersection vertex of two aligned records."""
import argparse,json,subprocess,sys
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
from overlap import HERE
sys.path.insert(0,str(HERE.parents[2]/'310-recombining-missing-face-snakes/trade'))
from regions import CSC,verify
def main(a):
    archive=HERE.parents[3]/'work/bank9.json';paths=[r['vertex_sequence'] for r in json.loads(archive.read_bytes())]
    jobs=[]
    if a.source=='parity':
        rows=json.loads((HERE/'parity-attaining-donor-frames.json').read_bytes())
        jobs=[(r['donors'][0],r['donors'][1],r['permutation'],r['translation']) for r in rows]
    else:
        for file in sorted(HERE.glob('joint-0-127-v-127-131-p0-362880-*.json')):
            d=json.loads(file.read_bytes())
            for record in [*d['attainers'].values(),*d['near_pairs']]:
                if record.get('maximum',1000)>=a.minimum:jobs.append((record['left'],record['right'],record['permutation'],record['translation']))
    unique={tuple([i,j,h,*p]):(i,j,p,h) for i,j,p,h in jobs};jobs=list(unique.values());assert jobs
    source=HERE.parents[2]/'310-recombining-missing-face-snakes/trade/UnionPaths.cs'
    ledger=[];found=None
    with TemporaryDirectory() as td:
        w=Path(td);left=w/'left';right=w/'right';maps=w/'maps';out=w/'result';exe=w/'union.exe'
        maps.write_text(','.join(map(str,range(512))))
        subprocess.run([CSC,'/nologo','/optimize+',f'/out:{exe}',source],check=True)
        for i,j,p,h in jobs[:a.count]:
            x=paths[i];y=[h^sum(((v>>k)&1)<<p[k] for k in range(9)) for v in paths[j]]
            left.write_text(','.join(map(str,x)));right.write_text(','.join(map(str,y)))
            subprocess.run(list(map(str,[exe,left,maps,out,192,a.cap,1,1,0,1,right,0])),check=True)
            lines=out.read_text().splitlines();s=list(map(int,lines[-1].split()[1:]))
            ledger.append(dict(donors=[i,j],permutation=p,translation=h,common=len(set(x)&set(y)),totals=s))
            for l in lines[:-1]:
                q=list(map(int,l.split()[-1].split(',')));verify(q,9,False)
                assert len(q)>=193 and set(x)&set(y)<=set(q)<=set(x)|set(y)
                found=dict(vertices=q,edges=len(q)-1,donors=[i,j],permutation=p,translation=h)
            if found:break
    result=dict(source_sha256=sha256(source.read_bytes()).hexdigest(),source=a.source,cap=a.cap,minimum=a.minimum,cases=ledger,witness=found)
    title=f'hybrid-{a.source}-{a.minimum}-{a.cap}-{a.count}.json';(HERE/title).write_text(json.dumps(result,separators=(',',':'))+'\n')
    if found:(HERE.parents[1]/'longer-snake.json').write_text(json.dumps(found)+'\n')
    print(title,len(ledger),sum(r['totals'][2] for r in ledger),sum(r['totals'][3] for r in ledger),bool(found))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('source',choices=('parity','joint'));p.add_argument('--cap',type=int,default=30000)
    p.add_argument('--count',type=int,default=100);p.add_argument('--minimum',type=int,default=125);main(p.parse_args())
