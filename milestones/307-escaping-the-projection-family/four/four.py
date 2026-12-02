"""Redraw four axes along an arbitrary donor interval and regrow both free ends."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
ROUND=HERE.parent
M=ROUND.parent
PRIOR=M/"306-joining-interior-segments"
sys.path.insert(0,str(PRIOR/"colour"))
from colour import banks,key,CSC,project

def once(source,old,new):
    assert source.count(old)==1,old
    return source.replace(old,new)

def sources(floor,target):
    base=once((PRIOR/"colour/Colour.cs").read_text(),"class Colour {","partial class Colour {")
    four=(PRIOR/"colour/Four.cs").read_text()
    start=four.index("        int choices=domAt[depth,best];")
    end=four.index("    static void Setup4()",start)
    four=four[:start]+"        return Branch4(depth,best);\n    }\n"+four[end:]
    four=once(four,"            }return true;\n        }\n        return Branch4", "            }return Regrow();\n        }\n        return Branch4")
    grow=(PRIOR/"colour/ColourGrow.cs").read_text()
    grow=once(grow,"++colourings;int[] even={0,3,5,6};int[] q=new int[count];","++colourings;int[] q=new int[count];")
    grow=once(grow,"for(int i=0;i<count;i++)q[i]=Inflate(baseSite[i],even[col[positionClass[i]]]^(side[i]*7));","for(int i=0;i<count;i++){int x=label[positionClass[i]]; q[i]=Inflate(baseSite[i],x|(((pop[x]+side[i])&1)<<3));}")
    grow=once(grow,"baseDim=n-3","baseDim=n-4")
    grow=once(grow,"if(pop[axes]==3)","if(pop[axes]==4 && axes>=int.Parse(args[10]) && axes<=int.Parse(args[11]))")
    grow=once(grow,"count=coreEdges+1;","count=coreEdges+1;Setup4();PrepareSymmetry();")
    start=grow.index("++chartFresh;if(!Build()");end=grow.index("\n",grow.index("if(exhausted)unknown++;",start))
    grow=grow[:start]+"++chartFresh;PrepareChart();"+grow[end:]
    grow=grow.replace('new long[3]',f'new long[{target-floor+1}]').replace('target-2',str(floor))
    grow=once(grow,'+String.Join(",",newLengths));output.Flush();','+String.Join(",",newLengths)+" "+anchoredCharts);output.Flush();')
    return [base,four,grow,(HERE/"Regrow4.cs").read_text()]

def bank(group,witness=None):
    if group=='q4':
        q=[0,1,3,7,6,14,12,13]
        return [q],['seven-edge path'],{key(q):'Q4-seven'},4
    if group=='q8':
        donors,ids,refs,_,dim=banks('q8')
        return donors,ids,refs,dim
    donors,ids,refs,_,dim=banks('records')
    if group=='short':donors,ids,_,_,dim=banks('short')
    if group in ('seven','witness'):
        f=PRIOR/'colour/outside-closure.json' if group=='seven' else Path(witness)
        data=json.loads(f.read_bytes())
        rows=data.get('outside_all') or data.get('witnesses') or data.get('paths') or [data]
        donors=data.get('target_paths') or [r['vertices'] for r in rows];ids=list(range(len(donors)))
    closure=runpy.run_path(str(PRIOR/'closure/closure.py'))
    rows,_=closure['starting']()
    for i,q in enumerate(rows):refs[key(q)]=f"189-seed-{i}"
    data=closure['read'](PRIOR/'closure/closure.json');old=None
    for r in data['new189']:
        if r['block']!=old:
            old=r['block'];block=closure['read'](PRIOR/'closure/blocks'/old)
        q=block['additions'][r['row']]['vertices']
        if 'trim' in r:q=q[r['trim']:r['trim']+190]
        refs[key(q)]=f"189-closure-{r['index']}"
    assert sum(len(k)==189 for k in refs)==3752
    return donors,ids,refs,dim

def verify(q,n):
    pos={v:i for i,v in enumerate(q)}
    assert len(pos)==len(q) and all(0<=v<1<<n for v in q)
    assert all((u^v).bit_count()==1 for u,v in zip(q,q[1:]))
    assert all(abs(i-pos.get(v^(1<<a),i))<=1 for i,v in enumerate(q) for a in range(n))

def main(a):
    donors,ids,refs,n=bank(a.group,a.witness)
    target=a.target or {4:8,8:98,9:192}[n]
    end=min(a.stop or len(donors),len(donors));low=target-2 if n!=9 else min(189,target-1)
    assert a.core<=min(len(q)-1 for q in donors) and a.step>0 and 0<=a.start<end and a.cap>0
    last=min((1<<n)-1,a.last);assert 0<=a.first<=last
    name=f"{a.group}-{a.core}-to{target}-{a.start}-{end}-step{a.step}-axes{a.first}-{last}-cap{a.cap}"
    if a.witness:name+="-"+Path(a.witness).stem
    code=sources(low,target);rows=[];hits=[]
    with TemporaryDirectory() as raw:
        w=Path(raw);exe=w/"four-grow.exe";inp=w/"donors";ref=w/"refs";out=w/"result"
        inp.write_text("\n".join(",".join(map(str,q)) for q in donors)+"\n",encoding='ascii')
        ref.write_text("\n".join("".join(map(str,k)) for k in refs)+"\n",encoding='ascii')
        fingerprint=sha256(inp.read_bytes()).hexdigest()
        cs=[]
        for i,s in enumerate(code):
            f=w/(str(i)+".cs");f.write_text(s,encoding='ascii');cs.append(f)
        if a.completed_native:
            old=Path(a.completed_native)
            for f in [inp,ref,*cs]:
                assert f.read_bytes()==(old/f.name).read_bytes()
            out.write_bytes((old/'result').read_bytes())
        else:
            subprocess.run([CSC,'/nologo','/optimize+','/main:GrowEntry',f'/out:{exe}',*cs],check=True,stdout=subprocess.PIPE)
            subprocess.run(list(map(str,[exe,inp,n,a.cap,a.core,target,a.start,end,a.step,ref,out,a.first,last])),check=True)
        for line in out.read_text().splitlines():
            tag,*v=line.split()
            if tag=="ROW":
                rows.append(list(map(int,v[:8]))+[list(map(int,s.split(","))) for s in v[8:10]]+[int(v[10])])
                continue
            assert tag=="PATH";i,mask,j,l,t=map(int,v[:5]);q=list(map(int,v[5].split(",")))
            assert len(q)==1+l+t+a.core and low<=len(q)-1<=target and mask.bit_count()==4 and a.first<=mask<=last
            assert project(q[l:l+a.core+1],mask,n)==project(donors[i][j:j+a.core+1],mask,n)
            verify(q,n)
            hit=dict(donor=ids[i],axes=mask,offset=j,free=[l,t],edges=len(q)-1,archive=refs.get(key(q)),vertices=q)
            hits.append(hit)
            if n==9 and len(q)>=193:(ROUND/'longer-snake.json').write_text(json.dumps(hit)+'\n')
    expected=sum(((len(q)-1-a.core)//a.step+1) for q in donors[a.start:end])*sum(m.bit_count()==4 for m in range(a.first,last+1))
    totals=rows[-1][1:];reached=any(h['edges']==target for h in hits)
    if not reached:assert totals[0]==expected
    record=dict(group=a.group,dimension=n,core=a.core,target=target,minimum_reported=low,donors=[a.start,end],offset_step=a.step,axes=[a.first,last],
                cap_per_distinct_chart=a.cap,source_sha256=[sha256(s.encode()).hexdigest() for s in code],
                bank_sha256=fingerprint,witness_input=a.witness,cumulative_columns=['donor','projected_intervals','after_cache','assignments','constraint_states','free_tail_states','capped','cache_resets','known','other','rank_two_anchors'],
                expected_chart_count=expected,complete_negative=(not reached and totals[5]==0 and len(rows)==end-a.start),rows=rows,totals=totals,witnesses=hits)
    (HERE/(name+'.json')).write_text(json.dumps(record,separators=(',',':'))+'\n',encoding='ascii')
    print(name,totals,'positive',reached,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('group',choices=['q4','q8','seven','records','short','witness']);p.add_argument('core',type=int)
    p.add_argument('--first',type=int,default=0);p.add_argument('--last',type=int,default=511)
    p.add_argument('--start',type=int,default=0);p.add_argument('--stop',type=int)
    p.add_argument('--step',type=int,default=1);p.add_argument('--cap',type=int,default=100000);p.add_argument('--target',type=int)
    p.add_argument('--completed-native',help='recover finished native output after an interrupted Python receipt')
    p.add_argument('--witness')
    main(p.parse_args())
