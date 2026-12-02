"""Find matching complete paths across the two components in a single cube frame."""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
from overlap import HERE,VCVARS
import argparse,json,subprocess

def main(a):
    source=HERE.parents[3]/'work/bank9.json'
    paths=[r['vertex_sequence'] for r in json.loads(source.read_bytes())]
    src=HERE/'joint.cpp';left=range(a.left,a.left_end);right=range(a.right,a.right_end)
    with TemporaryDirectory() as raw:
        p=Path(raw);f=p/'walks';out=p/'out';cmd=p/'build.cmd'
        f.write_text(f'{len(left)} {len(right)}\n'+''.join(f'{i} '+ ' '.join(map(str,paths[i]))+'\n' for i in (*left,*right)))
        cmd.write_text('@echo off\ncall "'+str(VCVARS)+'" >nul\nif errorlevel 1 exit /b 1\ncl /nologo /O2 /arch:AVX2 /EHsc /std:c++17 /Fe:joint.exe /Fo:joint.obj "'+str(src)+'"\n')
        subprocess.run(['cmd.exe','/d','/c',cmd.name],cwd=p,check=True)
        subprocess.run(list(map(str,[p/'joint.exe',f,out,a.envelope,a.start,a.stop,a.report])),cwd=p,check=True)
        lines=out.read_text().splitlines()
        def frame(i,j,h,perm):
            assert len(set(perm))==9 and i in left and j in right
            mapped=[h^sum(((x>>k)&1)<<perm[k] for k in range(9)) for x in paths[j]]
            shared=set(mapped)&set(paths[i]);balance=[sum((x.bit_count()&1)==b for x in shared) for b in (0,1)]
            return mapped,shared,balance
        best={}
        for key,line in zip(('total','smaller_parity'),lines[:2]):
            n,i,j,h,e,o,*perm=map(int,line.split());mapped,shared,balance=frame(i,j,h,perm)
            assert balance==[e,o] and n==(len(shared) if key=='total' else min(balance))
            best[key]=dict(score=n,left=i,right=j,permutation=perm,translation=h,parity_counts=balance,shared_vertices=sorted(shared),
                           left_vertices=paths[i],mapped_right_vertices=mapped)
        stats=list(map(int,lines[2].split()));assert stats[0]==a.stop-a.start
        near=[]
        for line in lines[5:]:
            i,j,n,count,h,e,o,*perm=map(int,line.split());mapped,shared,balance=frame(i,j,h,perm)
            assert balance==[e,o] and len(shared)==n and n>=a.report
            near.append(dict(left=i,right=j,maximum=n,attaining_placements=count,parity_counts=balance,translation=h,permutation=perm))
        res=dict(source_sha256=sha256(src.read_bytes()).hexdigest(),archive_sha256=sha256(source.read_bytes()).hexdigest(),left=[a.left,a.left_end],right=[a.right,a.right_end],
                 permutations=[a.start,a.stop],envelope_limit=a.envelope,sets_and_envelope_sizes=[[[int(y) for y in pair.split(',')] for pair in l.split()] for l in lines[3:5]],
                 totals=stats,attainers=best,report_threshold=a.report,near_pairs=near)
        name=f'joint-{a.left}-{a.left_end}-v-{a.right}-{a.right_end}-p{a.start}-{a.stop}-u{a.envelope}'+(f'-at{a.report}' if a.report>=0 else '')+'.json'
        (HERE/name).write_text(json.dumps(res,separators=(',',':'))+'\n')
        print(name,[(k,v['score'],v['left'],v['right'],v['parity_counts']) for k,v in best.items()],stats,res['sets_and_envelope_sizes'])
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--left',type=int,default=0);p.add_argument('--left-end',type=int,default=127)
    p.add_argument('--right',type=int,default=127);p.add_argument('--right-end',type=int,default=131)
    p.add_argument('--start',type=int,default=0);p.add_argument('--stop',type=int,default=362880)
    p.add_argument('--envelope',type=int,default=237);p.add_argument('--report',type=int,default=-1);main(p.parse_args())
