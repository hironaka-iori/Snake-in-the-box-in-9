"""Try coordinate transpositions on intervals of walks containing all marked sites."""
from regions import HERE,CSC,verify,word
from tempfile import TemporaryDirectory
from pathlib import Path
from hashlib import sha256
import argparse,json,subprocess

def main(a):
    if a.records:
        return record_search(a)
    source=next(HERE.glob('mixed*unmarked.json'))
    entries=json.loads(source.read_bytes())['entries']
    S={x for x in range(32) if 434365980>>x&1}
    walks=[]
    for r in entries:
        q=r['vertices'];assert S-set(q)=={9}
        for j in range(1,len(q)-1):
            if (q[j-1]^9).bit_count()!=1 or (q[j+1]^9).bit_count()!=1:continue
            s=q.copy();s[j]=9
            assert {v for v in s if v<32}==S and len(s)==len(set(s))
            walks.append(s)
    walks.append(json.loads((HERE/'one-chord-189.json').read_bytes())['vertices'])
    run(a,walks,S,189)

def record_search(a):
    source=HERE.parents[2]/'work/bank9.json'
    records=json.loads(source.read_bytes());walks=[];unique=set()
    for row in records:
        seq=row['vertex_sequence']
        for q in (seq,seq[::-1]):
            support=set(q)
            for b in range(9):
                v=q[-1]^(1<<b)
                if v in support:continue
                if sum((v^x).bit_count()==1 for x in q[:-1])!=1:continue
                s=q+[v];key=word(s)
                if key not in unique:unique.add(key);walks.append(s)
    run(a,walks,set(),192)

def run(a,walks,S,edges):
    with TemporaryDirectory() as raw:
        p=Path(raw);exe=p/'s.exe';bank=p/'seeds';out=p/'result';src=HERE/'Slides.cs'
        bank.write_text('\n'.join(','.join(map(str,s)) for s in walks),encoding='ascii')
        subprocess.run([CSC,'/nologo','/optimize+',f'/out:{exe}',src],check=True)
        subprocess.run(list(map(str,[exe,bank,(','.join(map(str,sorted(S))) or '-'),out,a.rounds,a.iterations,a.seed])),check=True)
        found={}
        for l in out.read_text().splitlines():
            if l.startswith('TOTAL '):stats=list(map(int,l.split()[1:]));continue
            i,q=l.split();q=list(map(int,q.split(',')));verify(q,9,False);assert len(q)==edges+1 and (not S or S=={v for v in q if v<32})
            found[word(q)]=dict(vertices=q,edges=len(q)-1,source=int(i))
        result=dict(source_sha256=sha256(src.read_bytes()).hexdigest(),bank_sha256=sha256(bank.read_bytes()).hexdigest(),source_walks=len(walks),edges=edges,rounds=a.rounds,iterations=a.iterations,seed=a.seed,totals=stats,entries=list(found.values()))
        (HERE/f'slides-{edges}-{a.rounds}-{a.iterations}-{a.seed}.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
        if edges>=192 and found:(HERE.parent/'longer-snake.json').write_text(json.dumps(next(iter(found.values())))+'\n')
        print(edges,len(walks),stats,len(found))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('rounds',type=int);p.add_argument('iterations',type=int);p.add_argument('seed',type=int);p.add_argument('--records',action='store_true');main(p.parse_args())

