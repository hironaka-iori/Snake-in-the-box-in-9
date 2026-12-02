"""Maximise the intersection of two banks of cube parity supports over signed permutations."""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import argparse,json,os,subprocess
HERE=Path(__file__).resolve().parent
SRC=HERE/'overlap.cpp'
VCVARS=Path(os.environ.get('ProgramFiles','C:/Program Files'))/'Microsoft Visual Studio/2022/Community/VC/Auxiliary/Build/vcvars64.bat'

def main(a):
    source=HERE.parent/'classes.json'
    rows=json.loads(source.read_bytes())['classes']
    left=range(a.left,a.left_end);right=range(a.right,a.right_end)
    with TemporaryDirectory() as raw:
        p=Path(raw);f=p/'supports';out=p/'result';cmd=p/'build.cmd'
        f.write_text(f'{len(left)} {len(right)}\n'+''.join(f'{i} '+ ' '.join(map(str,rows[i]['points']))+'\n' for i in (*left,*right)))
        cmd.write_text('@echo off\ncall "'+str(VCVARS)+'" >nul\nif errorlevel 1 exit /b 1\ncl /nologo /O2 /arch:AVX2 /EHsc /std:c++17 /Fe:overlap.exe /Fo:overlap.obj "'+str(SRC)+'"\n')
        subprocess.run(['cmd.exe','/d','/c',cmd.name],cwd=p,check=True)
        subprocess.run(list(map(str,[p/'overlap.exe',f,out,a.envelope,a.start,a.stop,a.report])),cwd=p,check=True)
        lines=out.read_text().splitlines();best,i,j,h,*perm=map(int,lines[0].split());stats=list(map(int,lines[1].split()))
        assert sorted(perm)==list(range(9)) and i in left and j in right
        def image(x):return h^sum(((x>>k)&1)<<perm[k] for k in range(9))
        shared=sorted(set(rows[i]['points'])&{image(v) for v in rows[j]['points']})
        assert len(shared)==best and stats[0]==a.stop-a.start
        res=dict(sets_sha256=sha256(source.read_bytes()).hexdigest(),source_sha256=sha256(SRC.read_bytes()).hexdigest(),left=[a.left,a.left_end],right=[a.right,a.right_end],
                 permutations=[a.start,a.stop],envelope_limit=a.envelope,sets_and_envelope_sizes=[[[int(y) for y in pair.split(',')] for pair in l.split()] for l in lines[2:4]],
                 totals=stats,maximum=best,attainer=dict(left=i,right=j,translation=h,permutation=perm,shared_vertices=shared))
        near=[]
        for row in lines[4:]:
            u,v,k,count,shift,*pi=map(int,row.split())
            mapped={shift^sum(((x>>b)&1)<<pi[b] for b in range(9)) for x in rows[v]['points']}
            assert len(mapped&set(rows[u]['points']))==k and k>=a.report
            near.append(dict(left=u,right=v,maximum=k,attaining_placements=count,translation=shift,permutation=pi))
        if a.report>=0:res.update(report_threshold=a.report,near_pairs=near)
        name=f'overlap-{a.left}-{a.left_end}-v-{a.right}-{a.right_end}-p{a.start}-{a.stop}-u{a.envelope}'+(f'-at{a.report}' if a.report>=0 else '')+'.json'
        (HERE/name).write_text(json.dumps(res,separators=(',',':'))+'\n');print(name,best,i,j,h,stats,res['sets_and_envelope_sizes'])
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--left',type=int,default=0);p.add_argument('--left-end',type=int,default=80)
    p.add_argument('--right',type=int,default=80);p.add_argument('--right-end',type=int,default=86)
    p.add_argument('--start',type=int,default=0);p.add_argument('--stop',type=int,default=362880);p.add_argument('--envelope',type=int,default=122);p.add_argument('--report',type=int,default=-1)
    main(p.parse_args())
