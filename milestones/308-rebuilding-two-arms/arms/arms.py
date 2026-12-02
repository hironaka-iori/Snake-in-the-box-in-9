"""Lift a terminal projected arm in four coordinates and extend both tips freely."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
M=HERE.parent.parent
sys.path.insert(0,str(M/'307-escaping-the-projection-family/four'))
import four

def sources(floor,target,close=False):
    code=four.sources(floor,target)
    grow=code[2]
    grow=four.once(grow,'        int tip=path[hi];',
        f"""        int tip=path[hi];
        int need={floor}-len;
        if(need>=5 && ((hi-hiCore)&3)==0 && Remaining(tip,need)<need){{++rightCuts;return;}}""")
    grow=four.once(grow,'        ++tailNodes;Right(lo,hi);',
        f"""        ++tailNodes;
        int need={floor}-(hi-lo);
        if(need>=5 && ((loCore-lo)&3)==0){{
            int left=Remaining(path[lo],need);
            if(left<need && left+Remaining(path[hi],need-left)<need){{++leftCuts;return;}}
        }}
        Right(lo,hi);""")
    grow=four.once(grow,'+" "+anchoredCharts);output.Flush();','+" "+anchoredCharts+" "+rightCuts+" "+leftCuts);output.Flush();')
    code[3]=four.once(code[3],'if(exhausted)unknown++;','if(exhausted){++unknown;output.WriteLine("CAPPED "+source+" "+axes+" "+originalOffset);}')
    code[2]=grow
    if close:
        marker='        for(int i=0;i<classes;i++)for(int j=i+1;j<classes;j++)if(constraint[i,j]!=15){'
        code[1]=four.once(code[1],marker,'        CloseTriples();\n'+marker)
        code.append((HERE/'Closure.cs').read_text())
    return [*code,(HERE/'Exterior.cs').read_text()]

def main(a):
    donors,ids,refs,_,n=four.banks(a.group)
    if a.bank:
        entries=json.loads(Path(a.bank).read_bytes())['entries']
        donors=[r['vertices'] for r in entries];ids=[r['label'] for r in entries]
    target={8:98,9:192}[n];floor=target-2
    last=min(a.stop,len(donors));assert 0<=a.start<last
    step=a.step or max(1,len(donors[0])-1-a.core)
    assert step>0 and a.cap>0
    name=f'{a.group}-{a.core}-{a.start}-{last}-step{step}-cap{a.cap}'
    if a.bank:name+='-'+Path(a.bank).stem
    if a.mask is not None:name+=f'-mask{a.mask}'
    allowed=range(1<<n) if a.mask is None else [a.mask]
    if a.close:name+='-closed'
    code=sources(floor,target,a.close);rows=[];hits=[];capped=[]
    with TemporaryDirectory() as raw:
        w=Path(raw);ex=w/'arms.exe';inp=w/'donors';ref=w/'known';out=w/'result'
        inp.write_text('\n'.join(','.join(map(str,q)) for q in donors)+'\n',encoding='ascii')
        ref.write_text('\n'.join(''.join(map(str,k)) for k in refs)+'\n',encoding='ascii')
        digest=sha256(inp.read_bytes()).hexdigest()
        cs=[]
        for i,t in enumerate(code):
            f=w/(str(i)+'.cs');f.write_text(t,encoding='ascii');cs.append(f)
        subprocess.run([four.CSC,'/nologo','/optimize+','/main:GrowEntry',f'/out:{ex}',*cs],check=True)
        subprocess.run(list(map(str,[ex,inp,n,a.cap,a.core,target,a.start,last,step,ref,out,min(allowed),max(allowed)])),check=True)
        for line in out.read_text().splitlines():
            tag,*r=line.split()
            if tag=='CAPPED':
                capped.append(list(map(int,r)))
            elif tag=='ROW':
                rows.append([*map(int,r[:8]),*[list(map(int,s.split(','))) for s in r[8:10]],*map(int,r[10:])])
            else:
                assert tag=='PATH'
                i,mask,j,l,t=map(int,r[:5]);q=list(map(int,r[5].split(',')))
                assert mask.bit_count()==4 and len(q)==l+t+a.core+1
                assert four.project(q[l:l+a.core+1],mask,n)==four.project(donors[i][j:j+a.core+1],mask,n)
                four.verify(q,n)
                hit=dict(donor=ids[i],axes=mask,source_offset=j,free=[l,t],edges=len(q)-1,archive=refs.get(four.key(q)),vertices=q)
                hits.append(hit)
                if n==9 and len(q)>=193:(HERE.parent/'longer-snake.json').write_text(json.dumps(hit)+'\n')
    cols=['donor','charts','distinct_charts','lifts','constraint_states','exterior_states','capped','cache_resets','archive_190_191_192' if n==9 else 'archive_96_97_98','other','rank_two_anchors','right_cuts','left_cuts']
    totals=rows[-1][1:];positive=any(h['edges']==target for h in hits)
    expected=sum(((len(q)-1-a.core)//step+1) for q in donors[a.start:last])*sum(k.bit_count()==4 for k in allowed)
    if not positive:assert totals[0]==expected and len(rows)==last-a.start
    result=dict(group=a.group,range=[a.start,last],core=a.core,offset_step=step,dimension=n,cap=a.cap,bank_sha256=digest,
        kernel_sha256=[sha256(t.encode()).hexdigest() for t in code],columns=cols,rows=rows,totals=totals,
        complete_negative=not positive and totals[5]==0,capped_charts=capped,witnesses=hits)
    (HERE/(name+'.json')).write_text(json.dumps(result,separators=(',',':'))+'\n',encoding='ascii')
    print(name,totals,positive,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('group',choices=('records','q8','short'));p.add_argument('core',type=int)
    p.add_argument('--start',type=int,default=0);p.add_argument('--stop',type=int,default=100000)
    p.add_argument('--step',type=int);p.add_argument('--cap',type=int,default=50000)
    p.add_argument('--close',action='store_true');p.add_argument('--bank');p.add_argument('--mask',type=int)
    main(p.parse_args())
