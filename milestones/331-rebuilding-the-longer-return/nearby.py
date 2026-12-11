"""Optimise both native return paths after bounded edits in the opposite facet."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from tempfile import gettempdir
import json
import subprocess
import sys

from census import HERE, PREVIOUS, regions


def engine():
    source=HERE/'Facet.cpp'
    digest=sha256(source.read_bytes()).hexdigest()
    tmp=Path(gettempdir())/('snake331-'+digest[:20])
    tmp.mkdir(exist_ok=True)
    exe=tmp/'facet.exe'
    if not exe.exists():
        vc='C:/Program Files/Microsoft Visual Studio/2022/Community/VC/Auxiliary/Build/vcvars64.bat'
        cmd=tmp/'compile.cmd'
        cmd.write_text(f'@echo off\ncall "{vc}" >nul\nif errorlevel 1 exit /b 1\ncl /nologo /O2 /EHsc /std:c++17 /Fe:facet.exe "{source}"\n',encoding='ascii')
        subprocess.run(['cmd.exe','/d','/c',str(cmd)],cwd=tmp,check=True,capture_output=True,timeout=90)
    return exe,digest


def source(name):
    if name=='marked':
        return json.loads((PREVIOUS/'longer-short-witness.json').read_bytes())['vertices']
    if name=='root':
        return json.loads((PREVIOUS/'geometry/catalogue.json').read_bytes())['records-any']['ordered_vertices']
    if name=='record73':
        return json.loads((PREVIOUS/'control/state73.json').read_bytes())['vertices']
    if name in ('record18','exact189'):
        filename='return-witness-191-18.json' if name=='record18' else 'return-witness-189.json'
        return json.loads((HERE.parent/'330-lengthening-two-returns/sources'/filename).read_bytes())['vertices']
    return json.loads(Path(name).read_bytes())['vertices']


def save(p,d):
    p.write_text(json.dumps(d,separators=(',',':'))+'\n',encoding='utf8',newline='\n')


def solve(exe,parts,far,losses,gains,minimum,seconds):
    fields=[losses,gains,minimum]
    for block in [*parts,sorted(far)]:
        fields.extend([len(block),*block])
    done=subprocess.run([str(exe)],input=(' '.join(map(str,fields))+'\n').encode(),
                        check=True,capture_output=True,timeout=seconds)
    rows=done.stdout.decode().splitlines()
    tag,best,total,forests,matched=rows[-1].split()
    assert tag=='s'
    results=[]
    for row in rows[:-1]:
        tag,length,*p=row.split()
        path=list(map(int,p))
        assert tag=='p' and int(length)==len(path)-1 and len(set(path))==len(path)
        assert all(((a^path[j]).bit_count()==1)==(j==i+1) for i,a in enumerate(path) for j in range(i+1,len(path)))
        F={v-256 for v in path if v>=256}
        assert len(far-F)<=losses and len(F-far)<=gains
        results.append(path)
    return dict(maximum=int(best),examined_far_sets=int(total),forest_count=int(forests),
                compatible_port_assignments=int(matched)),results


def main():
    ap=ArgumentParser()
    ap.add_argument('losses',type=int)
    ap.add_argument('gains',type=int)
    ap.add_argument('--names',nargs='+',default=['marked','root','record73'])
    ap.add_argument('--seconds',type=int,default=90)
    ap.add_argument('--report',type=int,default=173)
    ap.add_argument('--add-42',action='store_true')
    ap.add_argument('--add-193',action='store_true')
    args=ap.parse_args()
    fixed,components=regions()
    added=[]
    if args.add_42:
        assert fixed[0][0]==34
        fixed[0]=[42]+fixed[0]
        added.append(42)
    if args.add_193:
        assert fixed[1][0]==201
        fixed[1]=[193]+fixed[1]
        added.append(193)
    for v in added:
        components=[[u for u in c if u!=v and (u^v).bit_count()!=1] for c in components]
    exe,digest=engine()
    for name in args.names:
        parent=source(name)
        far={v-256 for v in parent if v>=256}
        outcome,models=solve(exe,fixed+components,far,args.losses,args.gains,args.report,args.seconds)
        witnesses=[]
        for p in models:
            h=sha256(','.join(map(str,p)).encode()).hexdigest()[:12]
            f=f'witness-{len(p)-1}-{h}.json'
            if not (HERE/f).exists():save(HERE/f,dict(edges=len(p)-1,vertices=p))
            witnesses.append(f)
        label=Path(name).stem+''.join('-'+str(v) for v in added)
        save(HERE/f'fixed-far-{label}-{args.losses}-{args.gains}.json',
             dict(parent=name,fixed=fixed,losses=args.losses,gains=args.gains,source_sha256=digest,
                  **outcome,witnesses=witnesses))
        print(label,args.losses,args.gains,outcome['maximum'],outcome['examined_far_sets'],flush=True)


if __name__=='__main__':
    main()
