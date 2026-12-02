"""Search archive repairs and grow from verified occurrences of the missing face."""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import sys
from hashlib import sha256
from itertools import permutations
from layered import HERE,verify,load
M=HERE.parents[3]
ROOT=M.parent
CSC=Path('C:/Windows/Microsoft.NET/Framework64/v4.0.30319/csc.exe')

def masks():
    pattern=load(HERE/'layered-cores.json')['face_mask']
    points=[x for x in range(32) if pattern>>x&1]
    orbit=set()
    for axes in permutations(range(5)):
        moved=[sum((v>>a&1)<<i for i,a in enumerate(axes)) for v in points]
        for t in range(32):orbit.add(sum(1<<(v^t) for v in moved))
    assert len(orbit)==960
    return orbit

def word(q):
    w=[a^b for a,b in zip(q,q[1:])]
    def norm(w):
        lookup={}
        return bytes(lookup.setdefault(x,len(lookup)) for x in w)
    return min(norm(w),norm(w[::-1]))

def main(a):
    orbit=masks()
    records=[r['vertex_sequence'] for r in load(ROOT/'work/bank9.json')]
    with TemporaryDirectory() as raw:
        p=Path(raw);paths=p/'paths';out=p/'out'
        if a.stage=='repair':
            maskfile=p/'masks'
            maskfile.write_text('\n'.join(map(str,sorted(orbit))),encoding='ascii')
            paths.write_text('\n'.join(','.join(map(str,q)) for q in records),encoding='ascii')
            cls='Rare';args=[maskfile,paths,out]
        else:
            repaired=load(HERE/'archive-repairs.json')['entries'] if (HERE/'archive-repairs.json').exists() else []
            previous=[r for f in sorted(HERE.glob('growth-*.json')) for r in load(f)['entries']]
            seeds=sorted(previous+repaired,key=lambda r:-r['edges'])[:100]+list(load(HERE/'layered-cores.json')['cores'])
            paths.write_text('\n'.join(','.join(map(str,r['vertices'])) for r in seeds),encoding='ascii')
            cls='GrowRare';args=[paths,out,a.rounds,a.width,a.seed]
        exe=p/'scan.exe';src=HERE/(cls+'.cs')
        seed_sha256=sha256(paths.read_bytes()).hexdigest()
        subprocess.run([CSC,'/nologo','/optimize+',f'/out:{exe}',src],check=True)
        subprocess.run(list(map(str,[exe,*args])),check=True)
        lines=out.read_text().splitlines();stats=None;rows=[];seen=set()
        for line in lines:
            if line.startswith('TOTAL'):stats=list(map(int,line.split()[1:]));continue
            if a.stage=='repair':
                i,mask,l,r,u,v,size=map(int,line.split())
                q=records[i][:l+1]+[u]+([v] if v>=0 else [])+records[i][r:]
                assert len(q)==size+1
                k=word(q)
                if k in seen:continue
                seen.add(k)
                axes=sorted(range(9),key=lambda j:not mask>>j&1)
                def relabel(x):return sum((x>>j&1)<<t for t,j in enumerate(axes))
                qq=list(map(relabel,q));faces={}
                for t in qq:faces[t>>5]=faces.get(t>>5,0)|(1<<(t&31))
                shift=next(s<<5 for s,x in faces.items() if x in orbit)
                q=[t^shift for t in qq];row=dict(source=i,mask=mask,retained_prefix_end=l,retained_suffix_start=r,inserted=[u,v][:1+(v>=0)])
            else:
                t,seq=line.split();q=list(map(int,seq.split(',')));row=dict(iteration=int(t))
            verify(q,9,False)
            fmask=sum(1<<v for v in q if v<32);assert fmask in orbit
            rows.append(dict(**row,edges=len(q)-1,vertices=q,induced_face_mask=fmask))
            if len(q)>=193:(M/'308-rebuilding-two-arms/longer-snake.json').write_text(json.dumps(rows[-1])+'\n')
        name='archive-repairs' if a.stage=='repair' else f'growth-{a.rounds}-{a.width}-{a.seed}'
        result=dict(stage=a.stage,seed_bank_sha256=seed_sha256,source_sha256=sha256(src.read_bytes()).hexdigest(),rounds=a.rounds,width=a.width,seed=a.seed,
              raw_repair_count_and_max=stats,entries=rows,best=max((r['edges'] for r in rows),default=None))
        (HERE/(name+'.json')).write_text(json.dumps(result,separators=(',',':'))+'\n',encoding='ascii')
        print(name,len(rows),result['best'],stats)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('stage',choices=['repair','grow'])
    p.add_argument('--rounds',type=int,default=180);p.add_argument('--width',type=int,default=128);p.add_argument('--seed',type=int,default=308)
    main(p.parse_args())
