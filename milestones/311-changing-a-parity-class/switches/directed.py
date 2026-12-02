"""Decide independent switches by an affine cube isometry on near-192 walks."""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import argparse,json,subprocess,sys
HERE=Path(__file__).resolve().parent
PREV=HERE.parents[1]/'310-recombining-missing-face-snakes/trade'
sys.path.insert(0,str(PREV))
from folds import bank
from regions import CSC,verify,word

def main(a):
    records={}
    for q in bank(False):records.setdefault(word(q),q)
    walks=list(records.values())[a.first:a.last]
    if a.control:walks=[[0,2,3,7,6]]
    with TemporaryDirectory() as raw:
        p=Path(raw);f=p/'walks';out=p/'result';ex=p/'switch.exe';src=HERE/('Bidirectional.cs' if a.fast else 'Directed.cs')
        f.write_text('\n'.join(','.join(map(str,q)) for q in walks))
        subprocess.run([CSC,'/nologo','/optimize+',f'/out:{ex}',src],check=True)
        command=[ex,f,out,a.kind,a.start,a.stop]
        if a.fast:command.append('inverse' if a.inverse else 'both')
        subprocess.run(list(map(str,command)),check=True)
        entries={}
        for l in out.read_text().splitlines():
            if l.startswith('TOTAL '):stats=list(map(int,l.split()[1:]));continue
            i,perm,h,values=l.split();seq=list(map(int,values.split(',')));order=list(map(int,perm.split(',')));i=int(i);h=int(h)
            verify(seq,9,False)
            def g(x):return sum(((x>>k)&1)<<order[k] for k in range(9))^h
            assert len(seq)==len(walks[i]) and all(y in (x,g(x)) for x,y in zip(walks[i],seq))
            entries.setdefault(word(seq),dict(vertices=seq,edges=len(seq)-1,walk=a.first+i,permutation=order,translation=h))
        res=dict(source_sha256=sha256(src.read_bytes()).hexdigest(),bank_sha256=sha256(f.read_bytes()).hexdigest(),walks=len(walks),walk_indices=[a.first,a.last],control=a.control,
                 cycle_type=a.kind,permutation_range=[a.start,a.stop],totals=stats,entries=list(entries.values()))
        prefix=('control' if a.control else 'directed')+('-fast' if a.fast else '')+('-inverse' if a.inverse else '')
        name=f'{prefix}-{a.kind}-{a.start}-{a.stop}-w{a.first}-{a.last}.json';(HERE/name).write_text(json.dumps(res,separators=(',',':'))+'\n')
        if not a.control and entries:(HERE.parent/'longer-snake.json').write_text(json.dumps(next(iter(entries.values())))+'\n')
        print(name,stats,len(entries))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('kind');p.add_argument('start',type=int);p.add_argument('stop',type=int)
    p.add_argument('--first',type=int,default=0);p.add_argument('--last',type=int,default=176);p.add_argument('--control',action='store_true');p.add_argument('--fast',action='store_true');p.add_argument('--inverse',action='store_true');main(p.parse_args())
