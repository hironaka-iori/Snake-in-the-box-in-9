"""Complete a native closure within a fixed number of omitted original opposite sites."""
import argparse
from hashlib import sha256
import gzip
import json
from pathlib import Path
import subprocess
import sys
from tempfile import gettempdir

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]
DATA=HERE.parent/'geometry/iterations'
sys.path.insert(0,str(DATA))
from iterate import reconstruct


def compiler():
    source=HERE/'Repair.cpp'
    digest=sha256(source.read_bytes()).hexdigest()
    work=Path(gettempdir())/('q9-repair329-'+digest[:18])
    work.mkdir(exist_ok=True)
    exe=work/'repair.exe'
    if not exe.exists():
        vc='C:/Program Files/Microsoft Visual Studio/2022/Community/VC/Auxiliary/Build/vcvars64.bat'
        cmd=work/'compile.cmd'
        cmd.write_text(f'@echo off\ncall "{vc}" >nul\nif errorlevel 1 exit /b 1\n'
                       f'cl /nologo /O2 /EHsc /std:c++17 /Fe:repair.exe "{source}"\n',encoding='ascii')
        subprocess.run(['cmd.exe','/d','/c',str(cmd)],cwd=work,check=True,timeout=70)
    return exe,digest


def check(p):
    assert len(p)==len(set(p)) and all(0<=v<512 for v in p)
    assert all(((a^p[j]).bit_count()==1)==(j==i+1) for i,a in enumerate(p) for j in range(i+1,len(p)))


def scope(label):
    obj=json.loads((DATA.parent/'catalogue.json').read_bytes())
    seed=obj.get(label,obj['near190-any'])['ordered_vertices']
    far={v for v in seed if v>=256}
    if label=='control':
        p=json.loads((M/'328-rebuilding-a-near-record-double-return/witness-191-cb120203bd1f.json').read_bytes())['vertices']
        check(p)
        return seed,far,[(set(p)&set(range(256)),set())]
    d=json.loads(gzip.decompress((DATA/(label+'.json.gz')).read_bytes()))
    assert d['reached_closure']
    rows=[]
    for i in range(len(d['states'])):
        runs=reconstruct(d,i)
        native=set().union(*runs.values())
        ports={256+runs[j][s] for j in d['movable_runs'] for s in (0,-1)}
        rows.append((native,ports))
    return seed,far,rows


def inherited(label,seed,far,native,ports,k):
    r328=M/'328-rebuilding-a-near-record-double-return'
    if label=='near190-any' and native=={v for v in seed if v<256}:
        proof=next(r for r in json.loads((r328/'decisions-32810.json').read_bytes()) if r['native_key']=='intact')
        assert set(proof['required'])==native|ports and proof['status']=='excluded' and proof['minimum']==191
        return 'Round 328 intact native mask'
    if label=='records-any':
        donor=set(seed)
    else:
        donor=set(json.loads((r328/'witness-191-cb120203bd1f.json').read_bytes())['vertices'])
    possible_missing=donor-(native|ports|far)
    needed=sum(max(0,4-sum(v.bit_count()%2==q for v in possible_missing)) for q in (0,1))
    if k<needed:
        return 'Round 311 parity bound, at least '+str(needed)+' far omissions'
    return None


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('allowance',type=int)
    ap.add_argument('--labels',nargs='+',default=['near190-any','records-any'])
    ap.add_argument('--support-bounds',action='store_true')
    args=ap.parse_args()
    exe,hashcode=compiler()
    for label in args.labels:
        seed,far,rows=scope(label)
        target=191 if label=='control' else 192
        check(seed)
        inputs=[]
        inherited_rows=[]
        for i,(native,ports) in enumerate(rows):
            reason=inherited(label,seed,far,native,ports,args.allowance) if args.support_bounds and label!='control' else None
            if reason:
                inherited_rows.append(dict(state=i,inherited=reason,retained_subsets=0,addition_nodes=0,degree_branches=0))
                continue
            fixed=native|ports
            fields=[i,target+1,args.allowance,len(fixed),len(far),*sorted(fixed),*sorted(far)]
            inputs.append(' '.join(map(str,fields))+'\n')
        result=subprocess.run([str(exe)],input=''.join(inputs).encode(),check=True,capture_output=True)
        ledger=inherited_rows
        for line in result.stdout.splitlines():
            i,subsets,nodes,repairs,*p=map(int,line.split())
            info=dict(state=i,retained_subsets=subsets,addition_nodes=nodes,degree_branches=repairs)
            if p:
                check(p)
                n,ports=rows[i]
                assert set(p)&set(range(256))==n and ports<=set(p) and len(far-set(p))<=args.allowance
                assert len(p)-1>=target
                info.update(vertices=p,edges=len(p)-1,omitted=sorted(far-set(p)),added=sorted(set(p)-n-far))
            ledger.append(info)
        ledger.sort(key=lambda r:r['state'])
        assert len(ledger)==len({r['state'] for r in ledger})
        assert len(ledger)==len(rows) or any(r.get('edges',0)>=192 for r in ledger)
        summary=dict(seed=label,parent_edges=len(seed)-1,maximum_omissions=args.allowance,target=target,
                     closure_states=len(rows),covered_states=len(ledger),source_sha256=hashcode,rows=ledger)
        dest=HERE/f'{label}-omit-{args.allowance}.json'
        dest.write_text(json.dumps(summary,separators=(',',':'))+'\n',encoding='utf8',newline='\n')
        print(label,args.allowance,len(ledger),sum(x['retained_subsets'] for x in ledger),
              sum(x['addition_nodes'] for x in ledger),ledger[-1].get('edges'),flush=True)


if __name__=='__main__':
    main()
