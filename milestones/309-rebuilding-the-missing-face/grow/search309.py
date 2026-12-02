"""Run a bounded search with preserved literal vertices of the saturated face."""
import argparse,json,sys,subprocess
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
HERE=Path(__file__).resolve().parent
M=HERE.parent.parent
OLD=M/'308-rebuilding-two-arms/theory/profiles/missing'
sys.path.insert(0,str(OLD))
from search import verify,masks,word,CSC
def main(a):
    known=json.loads((OLD/'snake-165.json').read_bytes())['vertices']
    seen={word(known):known}
    for f in sorted(HERE.glob('batch-*.json')):
        for r in json.loads(f.read_bytes())['chain']:
            q=r['vertices'];seen[word(q)]=q
    if a.extra:
        data=json.loads(Path(a.extra).read_bytes())
        for r in data.get('entries',data.get('seeds',[])):
            q=r['vertices'];seen[word(q)]=q
    seeds=sorted(seen.values(),key=len,reverse=True)[:80]
    for row in json.loads((OLD/'layered-cores.json').read_bytes())['cores']:seeds.append(row['vertices'])
    name=f'batch-{a.engine}-{a.rounds}-{a.width}-{a.seed}'
    sources=[(OLD/'GrowRare.cs').read_text()]
    if a.engine!='beam':
        sources[0]=sources[0].replace('class GrowRare{','partial class GrowRare{').replace('public static void Main','static void OriginalEntry')
        local=(HERE/'Improve.cs').read_text()
        if a.engine=='both':
            local=local.replace('public static void Main','static void LocalEntry')
        sources.append(local)
        if a.engine=='both':sources.append((HERE/'Both.cs').read_text())
    with TemporaryDirectory() as raw:
        p=Path(raw);bank=p/'bank';out=p/'out';exe=p/'regrow.exe';cs=[]
        bank.write_text('\n'.join(','.join(map(str,q)) for q in seeds),encoding='ascii')
        for i,s in enumerate(sources):
            f=p/f'{i}.cs';f.write_text(s,encoding='ascii');cs.append(f)
        subprocess.run([CSC,'/nologo','/optimize+',f'/out:{exe}',*cs],check=True)
        subprocess.run(list(map(str,[exe,bank,out,a.rounds,a.width,a.seed])),check=True)
        lines=out.read_text().splitlines();seedhash=sha256(bank.read_bytes()).hexdigest()
    orbit=masks();chain=[];stats={}
    for l in lines:
        if l.startswith('STATS'):
            stats=dict(t.split('=') for t in l.split()[1:]);continue
        t,w=l.split();q=list(map(int,w.split(',')));verify(q,9,False)
        mask=sum(1<<v for v in q if v<32);assert mask in orbit
        chain.append(dict(iteration=int(t),vertices=q,edges=len(q)-1,mask=mask))
        if len(q)>=193:(HERE.parent/'longer-snake.json').write_text(json.dumps(chain[-1])+'\n')
    assert chain
    res=dict(engine=a.engine,rounds=a.rounds,width=a.width,seed=a.seed,seed_bank_sha256=seedhash,
      seed_paths=len(seeds),source_sha256=[sha256(s.encode()).hexdigest() for s in sources],best=max(r['edges'] for r in chain),stats=stats,chain=chain)
    (HERE/(name+'.json')).write_text(json.dumps(res,separators=(',',':'))+'\n',encoding='ascii')
    print(name,res['best'],stats,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('engine',choices=('beam','local','both'));p.add_argument('rounds',type=int)
    p.add_argument('width',type=int);p.add_argument('seed',type=int);p.add_argument('--extra')
    main(p.parse_args())
