"""Grow the complete family from the Round 306 closure with a shorter retained interval."""
import argparse
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import runpy

HERE=Path(__file__).resolve().parent
PRIOR=HERE.parents[1]/"306-joining-interior-segments"/"closure"
previous=runpy.run_path(str(PRIOR/"closure.py"))
read,save,key,verify,project,bank,CSC=(previous[x] for x in ("read","save","key","verify","project","bank","CSC"))

def initial():
    donors,labels=previous["starting"]()
    record=read(PRIOR/"closure.json")
    assert record["closed"] and record["current189"]==3752
    recent=None
    for row in record["new189"]:
        if recent!=row["block"]:
            block=read(PRIOR/"blocks"/row["block"]);recent=row["block"]
        p=block["additions"][row["row"]]["vertices"]
        if "trim" in row:
            i=row["trim"];p=p[i:i+190]
        assert row["index"]==len(donors) and len(p)==190
        donors.append(p);labels.append("306:"+str(row["index"]))
    return donors,labels

def run(core,chunk):
    if not 150<=core<=167:raise ValueError(core)
    dest=HERE/str(core);dest.mkdir(exist_ok=True)
    donors,labels=initial()
    initial_keys=set(map(key,donors));seen=set(initial_keys);high=set()
    archive={key(q):name for name,q in bank("all")[2].items()}
    base,grow=previous["sources"]()
    source_hash={k:sha256(v.encode()).hexdigest() for k,v in [("colour",base),("growth",grow)]}
    inputs=sha256(b"".join(key(q) for q in donors)).hexdigest()
    report=dict(core=core,initial=len(donors),initial_sha256=inputs,source_sha256=source_hash,phases=[],new189=[],high=[])
    n_offsets=190-core;cursor=0;found=False
    with TemporaryDirectory() as tmp:
        w=Path(tmp);exe=w/"grow.exe"
        (w/"Colour.cs").write_text(base,encoding="ascii");(w/"Grow.cs").write_text(grow,encoding="ascii")
        subprocess.run([CSC,"/nologo","/optimize+","/main:GrowEntry",f"/out:{exe}",w/"Colour.cs",w/"Grow.cs"],check=True)
        while cursor<len(donors) and not found:
            end_phase=len(donors);phase=dict(start=cursor,stop=end_phase,blocks=[]);report["phases"].append(phase)
            while cursor<end_phase and not found:
                stop=min(cursor+chunk,end_phase)
                name=f"{cursor:06d}-{stop:06d}.json.gz";f=dest/name
                refs=seen|high
                snapshot=sha256(b"".join(sorted(refs))).hexdigest()
                if f.exists():
                    block=read(f)
                    assert block["reference_sha256"]==snapshot and block["core"]==core and block["source_sha256"]==source_hash
                else:
                    (w/"donors").write_text("\n".join(",".join(map(str,q)) for q in donors[cursor:stop])+"\n",encoding="ascii")
                    (w/"refs").write_text("\n".join("".join(map(str,k)) for k in sorted(refs))+"\n",encoding="ascii")
                    subprocess.run(list(map(str,[exe,w/"donors",9,2147483646,core,192,0,stop-cursor,1,w/"refs",w/"out"])),check=True)
                    additions=[];rows=[]
                    for line in (w/"out").read_text().splitlines():
                        typ,*v=line.split()
                        if typ=="ROW":
                            rows.append(list(map(int,v[:8]))+[list(map(int,t.split(","))) for t in v[8:]])
                        else:
                            assert typ=="PATH"
                            ix,mask,j,l,r=map(int,v[:5]);q=list(map(int,v[5].split(",")))
                            if key(q) not in refs:
                                additions.append(dict(source=cursor+ix,mask=mask,offset=j,free=[l,r],vertices=q))
                    block=dict(core=core,start=cursor,stop=stop,rows=rows,added=additions,source_sha256=source_hash,reference_sha256=snapshot)
                    save(f,block)
                assert block["start"]==cursor and block["stop"]==stop
                last=block["rows"][-1]
                positive=any(len(r["vertices"])==193 for r in block["added"])
                if not positive:
                    assert len(block["rows"])==stop-cursor and all(t[0]==i and t[1]==(i+1)*84*n_offsets and t[6]==0 for i,t in enumerate(block["rows"]))
                assert last[-1]==[sum(len(r["vertices"])==n+1 for r in block["added"]) for n in range(189,193)]
                for idx,ch in enumerate(block["added"]):
                    q=ch["vertices"];verify(q,9)
                    s=ch["source"];a=ch["mask"];j=ch["offset"];l,r=ch["free"]
                    assert cursor<=s<stop and a.bit_count()==3 and 0<=j<n_offsets and l+r+core+1==len(q)
                    p=donors[s];assert all(((x^y)&~a)==0 for x,y in zip(q[l:l+core+1],p[j:j+core+1]))
                    where=dict(file=name,row=idx,parent=s)
                    if len(q)>190:
                        k=key(q);assert k not in high;high.add(k);report["high"].append(dict(edges=len(q)-1,archive=archive.get(k),**where))
                        if len(q)==193:found=True;save(HERE.parent/"longer-snake.json",dict(**ch,core=core))
                    for at in range(len(q)-189):
                        part=q[at:at+190];k=key(part)
                        if k in seen:continue
                        report["new189"].append(dict(index=len(donors),trim=at,**where));donors.append(part);seen.add(k)
                        if len(report["new189"])==1:
                            save(dest/"first-exit.json",dict(source_vertices=p,source_label=labels[s],target_vertices=q,trim=at,core=core,**ch))
                            print("FIRST EXIT",s,idx,a,j,l,r,flush=True)
                phase["blocks"].append(name);cursor=stop
                report.update(searched=cursor,final189=len(seen),found192=found,closed=(not found and cursor==len(donors)))
                save(dest/"closure.json",report)
                print(core,cursor,end_phase,len(donors),len(high),flush=True)
            phase["new189"]=len(donors)-end_phase
            save(dest/"closure.json",report)
    print("finished",core,report["closed"],len(seen),len(high),flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("core",type=int);p.add_argument("--block",type=int,default=240)
    a=p.parse_args();run(a.core,a.block)
