"""Allow one exterior vertex in every maximum-overlap cross-family reconstruction."""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import argparse,json,sys,subprocess
HERE=Path(__file__).resolve().parent
M=HERE.parents[1]
SOURCES=M/'310-recombining-missing-face-snakes/trade'
sys.path.insert(0,str(SOURCES))
from regions import CSC,verify

def main(a):
    known=M/'311-changing-a-parity-class/parity/separation/joint-0-127-v-127-131-p0-362880-u221-at130.json'
    refs=json.loads(known.read_bytes())['near_pairs']
    paths=[r['vertex_sequence'] for r in json.loads((M.parent/'work/bank9.json').read_bytes())]
    frames=[]
    for r in refs:
        assert r['maximum']==130 and r['attaining_placements']==1
        A=paths[r['left']];B=[r['translation']^sum(((x>>k)&1)<<r['permutation'][k] for k in range(9)) for x in paths[r['right']]]
        assert len(set(A)&set(B))==130;frames.append((A,B))
    with TemporaryDirectory() as raw:
        p=Path(raw);bank=p/'bank';out=p/'out';exe=p/'cross.exe';orig=p/'UnionPaths.cs';src=HERE/'OneNew.cs'
        orig.write_text((SOURCES/'UnionPaths.cs').read_text().replace('class UnionPaths{','partial class UnionPaths{').replace('public static void Main','static void HistoricalMain'),encoding='ascii')
        bank.write_text('\n'.join(','.join(map(str,q)) for pair in frames for q in pair))
        subprocess.run([CSC,'/nologo','/optimize+',f'/out:{exe}',orig,src],check=True)
        subprocess.run(list(map(str,[exe,bank,out,a.cap,a.contacts,a.start,a.stop])),check=True)
        found=None;cases=[]
        for line in out.read_text().splitlines():
            kind,*row=line.split()
            if kind=='TOTAL':stats=list(map(int,row));continue
            if kind=='CASE':
                i,x,contacts,n,capped=map(int,row);cases.append(dict(frame=i,exterior=x,contacts=contacts,nodes=n,capped=bool(capped)));continue
            assert kind=='PATH';i,x,_=map(int,row[:3]);q=list(map(int,row[3].split(',')));verify(q,9,False);A,B=map(set,frames[i]);X=set(q)
            assert len(q)>=193 and A&B<=X and X-(A|B)=={x}
            found=dict(vertices=q,edges=len(q)-1,exterior=x,frame=refs[i])
        candidate=[]
        for i,(a0,b0) in enumerate(frames):
            A,B=set(a0),set(b0);I=A&B;U=A|B;internal={v for v in I if sum((v^(1<<k)) in I for k in range(9))==2}
            for x in sorted(set(range(512))-U):
                n={x^(1<<k) for k in range(9)}
                if len(I&n)<=min(2,a.contacts) and not n&internal:candidate.append((i,x))
        assert [(r['frame'],r['exterior']) for r in cases]==candidate[a.start:a.stop][:len(cases)]
        if not found:assert len(cases)==len(candidate[a.start:a.stop]) and stats[0]==len(candidate)
        result=dict(frames_sha256=sha256(known.read_bytes()).hexdigest(),kernel_sha256=sha256(orig.read_bytes()).hexdigest(),extra_sha256=sha256(src.read_bytes()).hexdigest(),
                    maximum_contacts=a.contacts,first=a.start,stop=a.stop,cap=a.cap,cases=cases,totals=stats,witness=found)
        name=f'one-new-c{a.contacts}-{a.start}-{a.stop}-cap{a.cap}.json';(HERE/name).write_text(json.dumps(result,separators=(',',':'))+'\n')
        if found:(HERE.parent/'longer-snake.json').write_text(json.dumps(found)+'\n')
        print(name,len(cases),stats,bool(found),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--cap',type=int,default=100000);p.add_argument('--contacts',type=int,default=2)
    p.add_argument('--start',type=int,default=0);p.add_argument('--stop',type=int,default=307);main(p.parse_args())
