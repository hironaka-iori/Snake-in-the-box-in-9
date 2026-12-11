"""Rebuild three opposite connectors around four native components and grow the two ends."""
from itertools import groupby
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip
import json
import random
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/'geometry/iterations'))
from iterate import reconstruct
sys.path.insert(0,str(HERE.parent/'326-rebuilding-two-connectors'))
from grow import rebuild, CSC

d=json.loads(gzip.decompress((HERE/'geometry/iterations/records-any.json.gz').read_bytes()))
short=json.loads((HERE/'short-return-73.json').read_bytes())['groups']['13'][0]['vertices']
eligible=json.loads((HERE/'longer-short-families.json').read_bytes())['groups']['further']
rng=random.Random(32975)
sources={}
starts=[]
for trial in range(3200):
    i=rng.choice([0,0,0]+eligible[:22])
    runs=reconstruct(d,i)
    pieces=[runs[0],runs[2],short,runs[6]]
    if rng.randrange(2): pieces[1:3]=reversed(pieces[1:3])
    pieces=[list(reversed(w)) if rng.randrange(2) else list(w) for w in pieces]
    if rng.randrange(4):
        pieces.insert(0,[pieces[0][0]+256])
    if rng.randrange(4):
        pieces.append([pieces[-1][-1]+256])
    path=rebuild(pieces,rng)
    if path:
        starts.append(path)
        sources[frozenset(v for v in path if v<256)]=i
assert starts
with TemporaryDirectory() as tmp:
    work=Path(tmp)
    exe=work/'grow.exe'
    subprocess.run([str(CSC),'/nologo','/optimize+','/out:'+str(exe),str(HERE.parent/'323-return-at-91/construct/TwoEnds.cs')],check=True,capture_output=True)
    source,out=work/'seeds.txt',work/'out.txt'
    source.write_text(''.join(','.join(map(str,w))+'\n' for w in starts),encoding='ascii')
    subprocess.run([str(exe),str(source),str(out),'144','14','32975'],check=True,timeout=30)
    stats,line=out.read_text().splitlines()
    w=list(map(int,line.split(',')))
    i=sources[frozenset(v for v in w if v<256)]
    runs=reconstruct(d,i)
    assert {short[0]+256,short[-1]+256,runs[2][0]+256,runs[2][-1]+256}<=set(w)
    assert len(set(w))==len(w) and all(((a^w[k]).bit_count()==1)==(k==j+1) for j,a in enumerate(w) for k in range(j+1,len(w)))
    dest=HERE/'longer-short-witness.json'
    dest.write_text(json.dumps(dict(vertices=w,edges=len(w)-1,long_representative=i,
        initial_paths=len(starts),growth_counts=stats,facet_runs=[len(list(g))-1 for _,g in groupby(w,lambda v:v>>8)]))+'\n',encoding='utf8')
    print(len(w)-1,'edges, longer return',i,'from',len(starts),'starting sequences')
