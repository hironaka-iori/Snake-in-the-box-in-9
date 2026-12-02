"""Decide independent position-wise switching by a common affine involution of the cube."""
from regions import HERE,CSC,verify,word
from tempfile import TemporaryDirectory
from pathlib import Path
from hashlib import sha256
import argparse,json,subprocess

def bank(near):
    if near:
        data=json.loads(next(HERE.glob('mixed*unmarked.json')).read_bytes())['entries']
        for r in data:
            q=r['vertices']
            for j in range(1,len(q)-1):
                if (q[j-1]^9).bit_count()==1 and (q[j+1]^9).bit_count()==1:
                    s=q.copy();s[j]=9;yield s
        yield json.loads((HERE/'one-chord-189.json').read_bytes())['vertices']
    else:
        for r in json.loads((HERE.parents[2]/'work/bank9.json').read_bytes()):
            seq=r['vertex_sequence']
            for q in (seq,seq[::-1]):
                for b in range(9):
                    z=q[-1]^(1<<b)
                    if z not in q and sum((z^v).bit_count()==1 for v in q[:-1])==1:yield q+[z]

def main(a):
    paths={}
    for q in bank(a.marked):paths.setdefault(tuple(q) if a.marked else word(q),q)
    src=HERE/'Folds.cs';walks=list(paths.values())
    with TemporaryDirectory() as raw:
        p=Path(raw);exe=p/'fold.exe';inp=p/'in';out=p/'out';inp.write_text('\n'.join(','.join(map(str,q)) for q in walks))
        subprocess.run([CSC,'/nologo','/optimize+',f'/out:{exe}',src],check=True)
        subprocess.run(list(map(str,[exe,inp,out,a.min,a.max,a.start,a.stop,'face' if a.marked else 'any'])),check=True)
        rows={}
        for s in out.read_text().splitlines():
            if s.startswith('TOTAL '):stats=list(map(int,s.split()[1:]));continue
            i,perm,shift,seq=s.split();q=list(map(int,seq.split(',')));verify(q,9,False)
            assert len(q)==len(walks[int(i)]) and (not a.marked or sum(1<<x for x in q if x<32)==434365980)
            rows[word(q)]=dict(vertices=q,edges=len(q)-1,source=int(i),permutation=list(map(int,perm.split(','))),translation=int(shift))
        result=dict(source_sha256=sha256(src.read_bytes()).hexdigest(),bank_sha256=sha256(inp.read_bytes()).hexdigest(),walks=len(walks),bounds=[a.min,a.max,a.start,a.stop],
                    marked=a.marked,totals=stats,entries=list(rows.values()))
        name=f'folds-{189 if a.marked else 192}-{a.min}-{a.max}-{a.start}-{a.stop}.json';(HERE/name).write_text(json.dumps(result,separators=(',',':'))+'\n')
        if rows and not a.marked:(HERE.parent/'longer-snake.json').write_text(json.dumps(next(iter(rows.values())))+'\n')
        print(name,len(walks),stats,len(rows),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('min',type=int);p.add_argument('max',type=int);p.add_argument('start',type=int);p.add_argument('stop',type=int);p.add_argument('--marked',action='store_true');main(p.parse_args())
