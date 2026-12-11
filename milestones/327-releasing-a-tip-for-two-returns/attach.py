"""Join far-facet terminal runs to fragments of earlier long partners."""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import groupby
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import random
import subprocess
import sys

HERE = Path(__file__).resolve().parent
M = HERE.parent
PREVIOUS = M/'326-rebuilding-two-connectors'
sys.path.insert(0,str(M/'323-return-at-91'/'construct'))
# This module has the same filename as the SAT driver in this round.
from importlib.util import spec_from_file_location, module_from_spec
spec=spec_from_file_location('attach323',M/'323-return-at-91/construct/construct.py')
prior=module_from_spec(spec)
spec.loader.exec_module(prior)
read=prior.read

def parts(p):
    return [list(g) for _,g in groupby(p,lambda v:v>>8)]

def save(file,data):
    file.write_text(json.dumps(data,separators=(',',':'))+'\n',encoding='utf8',newline='\n')

def main():
    ap=ArgumentParser()
    ap.add_argument('--seconds',type=int,default=12)
    ap.add_argument('--batches',type=int,default=4)
    ap.add_argument('--seed',type=int,default=327)
    ap.add_argument('--width',type=int,default=220)
    ap.add_argument('--offset',type=int,default=0)
    a=ap.parse_args()
    rnd=random.Random(a.seed)
    cases=read(PREVIOUS/'geometry/shortened.json')[str(a.offset)]['cases']
    parents=list(read(HERE/'partners.json'))
    starts=[]
    by_native={}
    for i,r in enumerate(cases):
        if r['restores_89']:
            continue
        by_native[frozenset(r['arm']).union(*r['other_native_runs'])]=i
        for c in r['charts']:
            starts.append(c['vertices'])
    for p in sorted(PREVIOUS.glob('witness*.json')):
        parents.extend([v-256 for v in run] for run in parts(read(p)['vertices']) if run[0]>=256 and len(run)>=9)
    best=max(starts,key=len)
    for p in sorted(HERE.glob('witness-*.json')):
        r=read(p)
        if r['offset']==a.offset and len(r['vertices'])>len(best):
            best=r['vertices']
    ledger=[]
    with TemporaryDirectory() as folder:
        t=Path(folder)
        exe=t/'beam.exe'
        subprocess.run([prior.CSC,'/nologo','/optimize+','/out:'+str(exe),str(M/'323-return-at-91/construct/TwoEnds.cs')],
                       check=True,capture_output=True)
        for batch in range(a.batches):
            seeds=[]
            selected=rnd.sample(starts,min(25,len(starts)))
            for p in selected:
                for oriented in (p,p[::-1]):
                    if oriented[-1]<256:
                        continue
                    got=prior.attach(oriented,parents,14)
                    got.sort(key=len,reverse=True)
                    seeds.extend(got[:2])
                    if got and got[0][0]>=256:
                        other=prior.attach(got[0][::-1],parents,8)
                        seeds.extend(sorted(other,key=len,reverse=True)[:1])
            seeds=[best,*sorted(seeds,key=len,reverse=True),*selected]
            seeds=list(dict.fromkeys(map(tuple,seeds)))
            inp,out=t/'seeds.txt',t/'result.txt'
            inp.write_text(''.join(','.join(map(str,p))+'\n' for p in seeds),encoding='ascii')
            seed=rnd.randrange(2**30)
            subprocess.run([str(exe),str(inp),str(out),str(a.width),str(a.seconds),str(seed)],
                           check=True,timeout=a.seconds+10)
            counts,line=out.read_text().splitlines()
            p=list(map(int,line.split(',')))
            assert len(set(p))==len(p) and all(((u^p[j]).bit_count()==1)==(j==i+1)
                   for i,u in enumerate(p) for j in range(i+1,len(p)))
            i=by_native[frozenset(v for v in p if v<256)]
            edges=len(p)-1
            key=sha256(','.join(map(str,p)).encode()).hexdigest()[:12]
            file=f'witness-{edges}-{key}.json'
            save(HERE/file,dict(edges=edges,vertices=p,offset=a.offset,case=i,
                                facet_runs=[len(run)-1 for run in parts(p)]))
            ledger.append(dict(batch=batch,count=len(seeds),seed=seed,file=file,
                               counts=list(map(int,counts.split()))))
            save(HERE/f'attachments-{a.seed}.json',ledger)
            print(batch,i,edges,flush=True)
            if len(p)>=len(best):
                best=p
                parents.extend([v-256 for v in run] for run in parts(p) if run[0]>=256 and len(run)>=12)
            if edges>=192:
                break

if __name__=='__main__':
    main()
