"""Reconstruct paths in the six closest frames using exactly two exterior vertices."""
from one_new import HERE,M,SOURCES,CSC,verify
from pathlib import Path
from hashlib import sha256
from itertools import combinations
from collections import Counter
from tempfile import TemporaryDirectory
import subprocess,json,argparse

def status(I,x,y):
    forced=I|{x,y}
    adj={v:[v^(1<<b) for b in range(9) if v^(1<<b) in forced] for v in forced}
    if any(len(n)>2 for n in adj.values()):return 'degree'
    reached=set()
    for endpoint,neighbours in adj.items():
        if endpoint in reached or len(neighbours)>1:continue
        trail=[endpoint]
        while trail:
            v=trail.pop()
            if v in reached:continue
            reached.add(v);trail.extend(adj[v])
    return 'search' if reached==forced else 'cycle'

def main(a):
    source=M/'311-changing-a-parity-class/parity/separation/joint-0-127-v-127-131-p0-362880-u221-at130.json'
    refs=json.loads(source.read_bytes())['near_pairs'];paths=[r['vertex_sequence'] for r in json.loads((M.parent/'work/bank9.json').read_bytes())]
    base=(SOURCES/'UnionPaths.cs').read_text().replace('class UnionPaths{','partial class UnionPaths{').replace('public static void Main','static void HistoricalMain')
    src=HERE/'TwoNew.cs';d=HERE/'two-new-checkpoints';d.mkdir(exist_ok=True);witness=None
    with TemporaryDirectory() as raw:
        p=Path(raw);orig=p/'UnionPaths.cs';orig.write_text(base,encoding='ascii');exe=p/'two.exe'
        subprocess.run([CSC,'/nologo','/optimize+',f'/out:{exe}',orig,src],check=True)
        for i in range(a.first,a.stop):
            r=refs[i];A=paths[r['left']];B=[r['translation']^sum(((x>>b)&1)<<r['permutation'][b] for b in range(9)) for x in paths[r['right']]]
            I=set(A)&set(B);U=set(A)|set(B);assert len(I)==130
            F={v for v in I if sum((v^(1<<k)) in I for k in range(9))==2}
            ext=[x for x in range(512) if x not in U and sum((x^(1<<b)) in I for b in range(9))<=2 and all((x^(1<<b)) not in F for b in range(9))]
            pairs=list(combinations(ext,2));file=d/f'frame-{i}-cap{a.cap}.tsv';bank=p/'bank'
            bank.write_text('\n'.join(','.join(map(str,q)) for q in (A,B,ext)))
            sig=sha256(b''.join(f.read_bytes() for f in (src,orig,bank))).hexdigest()
            if file.exists():
                previous=file.read_text().splitlines();assert previous[0]=='SOURCES '+sig
            else:
                file.write_text('SOURCES '+sig+'\n',encoding='ascii');previous=[]
            done=sum(line.startswith('CASE ') for line in previous)
            if done<len(pairs) and not any(line.startswith('PATH ') for line in previous):
                subprocess.run(list(map(str,[exe,bank,file,a.cap,done,len(pairs)])),check=True)
            counts=Counter();hist=Counter();n=0;maxnodes=0
            for line in file.read_text().splitlines()[1:]:
                tag,*v=line.split()
                if tag=='CASE':
                    rank,x,y=map(int,v[:3]);why=v[3];nodes,capped=map(int,v[4:])
                    assert n==rank and (x,y)==pairs[rank] and status(I,x,y)==why
                    n+=1;hist[why]+=1;counts['nodes']+=nodes;counts['capped']+=capped;maxnodes=max(maxnodes,nodes);continue
                assert tag=='PATH';rank,x,y=map(int,v[:3]);q=list(map(int,v[3].split(',')));verify(q,9,False)
                assert (x,y)==pairs[rank] and len(q)>=193 and I<=set(q) and set(q)-U=={x,y}
                witness=dict(frame=r,exterior=[x,y],vertices=q,edges=len(q)-1)
                (HERE.parent/'longer-snake.json').write_text(json.dumps(witness)+'\n')
            assert witness or len(pairs)==n
            result=dict(frame=i,donors=[r['left'],r['right']],cap=a.cap,candidate_sites=len(ext),total_pairs=len(pairs),completed=n,filters=hist,
                        statuses=dict(counts),largest_tree=maxnodes,checkpoint=file.name,checkpoint_sha256=sha256(file.read_bytes()).hexdigest(),sources=sig,witness=witness)
            (d/f'frame-{i}-cap{a.cap}.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
            print(i,len(pairs),dict(hist),dict(counts),bool(witness),flush=True)
            if witness:break
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--first',type=int,default=0);p.add_argument('--stop',type=int,default=6);p.add_argument('--cap',type=int,default=120000);main(p.parse_args())
