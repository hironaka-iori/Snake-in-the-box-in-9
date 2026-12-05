"""Search projected bridge replacements and verify recovered paths in the cube."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from folded_lift import check_path, lift
from joins import HERE, M, CSC, source


def run(bank, start, stop, removed, added):
    n = 9
    if bank == 'eight97':
        n = 8
        data = json.loads((M/'276-partners-of-optimal-arms/input-arms.json').read_bytes())
        donors = [v['path'] for v in data['classification'].values() if len(v['path'])==98][start:stop]
    elif bank == 'eight96':
        n = 8
        data = json.loads((M/'248-rooted-arm-capacity/parents.json').read_bytes())
        donors = [row['path'] for row in data['rows'] if row['edges']==96][start:stop]
    else:
        donors = source(bank,start,stop)[2]
    if not donors or added < 1 or added <= removed:
        raise ValueError('need donors and a positive-length gain')
    with TemporaryDirectory() as tmp:
        d=Path(tmp)
        (d/'paths').write_text('\n'.join(str(k)+' '+','.join(map(str,p))
                                         for k,p in enumerate(donors,start)))
        exe=d/'edit.exe'
        subprocess.run([CSC,'/nologo','/optimize+','/main:Edit',f'/out:{exe}',HERE/'Fold.cs',HERE/'Edit.cs'],check=True)
        totals=subprocess.check_output(list(map(str,[exe,d/'paths',d/'out',removed,added,n])),text=True)
        successes={}
        placements={}
        witnesses=[]
        for line in (d/'out').read_text().splitlines():
            tag,*fields=line.split()
            if tag=='D':
                successes[int(fields[0])]=int(fields[1])
                continue
            if tag=='P':
                placements[int(fields[0])]=list(map(int,fields[1].split(',')))
                continue
            idx,a,b,i=map(int,fields[:4])
            middle=list(map(int,fields[4].split(',')))
            p=[(v&255)|((v>>8)<<(n-1)) for v in map(int,fields[5].split(','))]
            def project(v):
                return ((v&((1<<b)-1))|((v>>(b+1))<<b))^(((v>>b)&1)<<a)
            q=list(map(project,donors[idx-start]))
            j=i+removed
            shift=q[i]^middle[-1]^q[j]
            w=q[:i+1]+[q[i]^v for v in middle[1:-1]]+[v^shift for v in q[j:]]
            assert [v% (1<<(n-1)) ^ ((v>>(n-1))<<a) for v in p]==w
            q9, assignments=lift(w,n-1,a)
            assert assignments and len(p)==len(donors[idx-start])+added-removed
            check_path(q9,n)
            check_path(p,n)
            witnesses.append(dict(donor=idx,fold=[a,b],cut=i,connector=middle,vertices=p,
                                  sheet_assignments=assignments))
    attempts,across,inside,count,examples=map(int,totals.split())
    expected=sum(len(p)-removed for p in donors)*(n*(n-1)//2)*(n-1)**added
    assert len(witnesses)==examples and attempts==expected and sum(successes.values())==count
    result=dict(bank=bank,range=[start,stop],donors=len(donors),dimension=n,removed=removed,added=added,
                labelled_cases=attempts,passing_outer_contacts=across,passing_inner_contacts=inside,
                liftable_cases=count,by_donor=successes,positive_placements=placements,witnesses=witnesses)
    stem=f'edits-{bank}-{start}-{stop}-{removed}-{added}'
    (HERE/(stem+'.json')).write_text(json.dumps(result,separators=(',',':'))+'\n')
    print({k:v for k,v in result.items() if k not in ('by_donor','positive_placements','witnesses')},flush=True)


if __name__=='__main__':
    run(sys.argv[1],*map(int,sys.argv[2:]))
