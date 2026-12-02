"""Regroup and reconnect mandatory intervals after separated literal deletions."""
from search309 import HERE,CSC,word,masks,verify
import json,subprocess,argparse
from tempfile import TemporaryDirectory
from pathlib import Path
from hashlib import sha256

def main(a):
    seeds={}
    shared=HERE.parent/'transplant/high-seeds.json'
    for f in [*([shared] if shared.exists() else []),*sorted(HERE.glob('*-normalised.json')),*sorted(HERE.glob('batch-*.json')),*sorted(HERE.glob('trade-*.json'))]:
        if f.name==a.exclude:continue
        data=json.loads(f.read_bytes())
        for r in data.get('chain',data.get('entries',data.get('seeds',[]))):
            if r['edges']>=a.minimum:seeds[word(r['vertices'])]=r['vertices']
    bank=sorted(seeds.values(),key=lambda q:-len(q))[a.start:a.start+a.count]
    assert bank
    with TemporaryDirectory() as raw:
        p=Path(raw);ex=p/'trade.exe';inp=p/'bank';out=p/'result';src=HERE/'Trade.cs'
        inp.write_text('\n'.join(','.join(map(str,q)) for q in bank),encoding='ascii')
        subprocess.run([CSC,'/nologo','/optimize+',f'/out:{ex}',src],check=True)
        subprocess.run(list(map(str,[ex,inp,out,a.delete,a.gain,a.limit,a.floor,a.cap,a.sample,a.seed])),check=True)
        rows=[];seen=set();orb=masks()
        for l in out.read_text().splitlines():
            tag,*entry=l.split()
            if tag=='TOTAL':stats=list(map(int,entry));continue
            donor=int(entry[0]);q=list(map(int,entry[1].split(',')));key=word(q)
            if key in seen:continue
            seen.add(key);verify(q,9,False)
            mask=sum(1<<v for v in q if v<32);assert mask in orb
            removed=set(bank[donor])-set(q);added=set(q)-set(bank[donor])
            assert len(removed)<=a.delete and not any(v<32 for v in removed)
            assert len(q)-len(bank[donor])<=a.gain
            rows.append(dict(vertices=q,edges=len(q)-1,source=donor,removed=sorted(removed),added=sorted(added)))
        name=f'trade-d{a.delete}-g{a.gain}-{a.start}-{len(bank)}-min{a.minimum}-f{a.floor}-s{a.sample}-cap{a.cap}-{a.seed}'
        data=dict(delete=a.delete,gain=a.gain,reported_floor=a.floor,cap=a.cap,sampled_per_donor=a.sample,source_sha256=sha256(src.read_bytes()).hexdigest(),
           input_bank_sha256=sha256(inp.read_bytes()).hexdigest(),donor_keys=[word(q).hex() for q in bank],totals=stats,entries=rows)
        (HERE/(name+'.json')).write_text(json.dumps(data,separators=(',',':'))+'\n')
        if stats[-1]>=192:(HERE.parent/'longer-snake.json').write_text(json.dumps(max(rows,key=lambda r:r['edges']))+'\n')
        print(name,stats,'retained',len(rows),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('delete',type=int);p.add_argument('gain',type=int);p.add_argument('--minimum',type=int,default=187)
    p.add_argument('--floor',type=int,default=187);p.add_argument('--start',type=int,default=0);p.add_argument('--count',type=int,default=1)
    p.add_argument('--sample',type=int,default=0);p.add_argument('--seed',type=int,default=309);p.add_argument('--cap',type=int,default=30000)
    p.add_argument('--limit',type=int,default=100);p.add_argument('--exclude',default='');main(p.parse_args())
