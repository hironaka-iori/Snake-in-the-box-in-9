"""Place independent eight-cube donor intervals inside a folded nine-cube path."""
import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from folded_lift import check_path, lift
from joins import HERE, CSC, paths, source, windows


def run(host_bank, index, guest_bank, removed, gain, cuts):
    host,=source(host_bank,index,index+1)[2]
    guests=windows(paths(guest_bank),removed+gain)
    if cuts=='all':
        places=list(range(len(host)-removed))
    elif cuts=='ends':
        places=sorted({0,len(host)-1-removed})
    elif cuts=='runs':
        transitions=[x^y for x,y in zip(host,host[1:])]
        rare=min(transitions,key=lambda d:(transitions.count(d),d))
        endpoints={0,len(host)-1}
        for j,t in enumerate(transitions):
            if t==rare:
                endpoints.update([j,j+1])
        places=sorted({i for v in endpoints for i in [v,v-removed] if 0<=i<len(host)-removed})
    else:
        places=list(map(int,cuts.split(',')))
    if not places or not guests or removed+gain<2:
        raise ValueError('empty donor or cut collection')
    with TemporaryDirectory() as tmp:
        d=Path(tmp)
        (d/'host').write_text(','.join(map(str,host)))
        (d/'guests').write_text('\n'.join(','.join(map(str,g)) for g in guests))
        exe=d/'transplant.exe'
        subprocess.run([CSC,'/nologo','/optimize+','/main:Transplant',f'/out:{exe}',HERE/'Fold.cs',HERE/'Transplant.cs'],check=True)
        counts=subprocess.check_output(list(map(str,[exe,d/'host',d/'guests',d/'out',removed,','.join(map(str,places))])),text=True)
        examples=[]
        for line in (d/'out').read_text().splitlines():
            guest,a,b,i,axes,vs=line.split()
            a,b,i=map(int,(a,b,i));perm=list(map(int,axes.split(',')))
            w=[((v&((1<<b)-1))|((v>>(b+1))<<b))^(((v>>b)&1)<<a) for v in host]
            arm=[w[i]^sum(1<<p for k,p in enumerate(perm) if v>>k&1) for v in guests[int(guest)]]
            j=i+removed;shift=arm[-1]^w[j]
            proposal=w[:i]+arm[:-1]+[v^shift for v in w[j:]]
            q=list(map(int,vs.split(',')))
            assert len(q)==len(host)+gain and [v%256^((v>>8)<<a) for v in q]==proposal
            alt,assignments=lift(proposal,8,a)
            assert assignments
            check_path(alt,9);check_path(q,9)
            examples.append(dict(guest_index=int(guest),guest=guests[int(guest)],axis=a,other=b,cut=i,
                                 permutation=perm,sheet_assignments=assignments,vertices=q))
    perms,locations,passed,successes=map(int,counts.split())
    assert perms==40320 and locations==36*len(places)
    result=dict(host_bank=host_bank,index=index,guest_bank=guest_bank,guest_edges=removed+gain,
                removed=removed,gain=gain,cuts=places,rooted_guests=len(guests),
                labelled_cases=len(guests)*perms*locations,passing_contacts=passed,
                liftable_cases=successes,witnesses=examples)
    name=f'transplant-{host_bank}-{index}-{guest_bank}-{removed}-{gain}-{cuts}.json'
    (HERE/name).write_text(json.dumps(result,separators=(',',':'))+'\n')
    print({k:v for k,v in result.items() if k not in ('cuts','witnesses')},flush=True)


if __name__=='__main__':
    bank,index,guests,removed,gain,cuts=sys.argv[1:]
    run(bank,int(index),guests,int(removed),int(gain),cuts)
