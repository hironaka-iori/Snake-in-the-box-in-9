"""Enumerate all three-coordinate redrawings of a donor interval and both free tails."""
import argparse
import sys
import json
from hashlib import sha256
from tempfile import TemporaryDirectory
from pathlib import Path
import subprocess
from colour import HERE,ROOT,banks,project,CSC,key

def main(a):
    if a.group in ("facet188","facet189","new189"):
        sys.path.insert(0,str(HERE.parent/"parity"))
        from seedpaths import facet_bank, archive_windows
        _,_,refs,_,dim=banks("records")
        if a.group=="new189":
            seen={}
            for filename in a.parents:
                ledger=json.loads((HERE/filename).read_bytes())
                for i,row in enumerate(ledger["outside_all"] if "outside_all" in ledger else ledger["witnesses"]):
                    if len(row["vertices"])==190 and row.get("archive",row.get("catalogue_source")) is None:
                        seen.setdefault(key(row["vertices"]),(f"{filename}#{i}",row["vertices"]))
            ids=[i for i,_ in seen.values()];donors=[q for _,q in seen.values()]
        else:
            rows=facet_bank(a.group+"-outside");ids=list(rows);donors=list(rows.values())
        if a.harvest:
            for k in archive_windows(189):refs[k]="window"
            for label,q in facet_bank("facet189").items():refs.setdefault(key(q),label)
    else:
        donors,ids,refs,_,dim=banks(a.group)
    end=min(len(donors),a.stop or len(donors));target=98 if dim==8 else 192
    assert 0<=a.start<end and 0<a.core<=len(donors[0])-1
    name=f"grow-{a.group}-{a.core}-{a.start}-{end}-step{a.step}-cap{a.cap}"
    rawsrc=(HERE/"Colour.cs").read_text()
    assert rawsrc.count("class Colour {")==rawsrc.count("if(depth==classes)return true;")==1
    kernel=rawsrc.replace("class Colour {","partial class Colour {").replace("if(depth==classes)return true;","if(depth==classes)return Regrow();")
    grow_source=(HERE/"ColourGrow.cs").read_text()
    minimum=target-2
    if a.harvest:
        assert dim==9 and a.group in ("new189","facet188","facet189")
        grow_source=grow_source.replace("new long[3]","new long[4]").replace("target-2","target-3")
        minimum=target-3
        name+="-harvest"
    hits=[];report_rows=[]
    with TemporaryDirectory() as raw:
        work=Path(raw);ex=work/"grow.exe";data=work/"bank";ref=work/"reference";out=work/"result"
        data.write_text("\n".join(",".join(map(str,q)) for q in donors)+"\n",encoding="ascii")
        digest=sha256(data.read_bytes()).hexdigest()
        ref.write_text("\n".join("".join(str(x) for x in k) for k in refs)+"\n",encoding="ascii")
        src=work/"Kernel.cs";src.write_text(kernel,encoding="ascii")
        extra=work/"Grow.cs";extra.write_text(grow_source,encoding="ascii")
        subprocess.run([CSC,"/nologo","/optimize+","/main:GrowEntry",f"/out:{ex}",src,extra],check=True)
        subprocess.run(list(map(str,[ex,data,dim,a.cap,a.core,target,a.start,end,a.step,ref,out])),check=True)
        for line in out.read_text().splitlines():
            f=line.split()
            if f[0]=="ROW":
                row=list(map(int,f[1:9]))+[list(map(int,z.split(","))) for z in f[9:]]
                report_rows.append(row);continue
            assert f[0]=="PATH"
            idx,mask,offset,left,right=map(int,f[1:6]);q=list(map(int,f[6].split(",")))
            assert len(q)==1+left+a.core+right and minimum<=len(q)-1<=target
            assert project(q[left:left+a.core+1],mask,dim)==project(donors[idx][offset:offset+a.core+1],mask,dim)
            pos={v:i for i,v in enumerate(q)}
            assert len(q)==len(pos) and all(0<=v<1<<dim for v in q)
            assert all((v^z).bit_count()==1 for v,z in zip(q,q[1:]))
            assert all(abs(i-pos.get(v^(1<<axis),i))<=1 for i,v in enumerate(q) for axis in range(dim))
            hit=dict(edges=len(q)-1,donor=ids[idx],axes=[j for j in range(dim) if mask>>j&1],offset=offset,
                     free=[left,right],archive=refs.get(key(q)),vertices=q)
            hits.append(hit)
            if dim==9 and len(q)>=193:(HERE.parent/"longer-snake.json").write_text(json.dumps(hit)+"\n")
    last=report_rows[-1]
    report=dict(group=a.group,core=a.core,target=target,donors=[a.start,end],step=a.step,colour_cap_per_chart=a.cap,
                kernel_sha256=sha256(kernel.encode()).hexdigest(),grow_sha256=sha256(grow_source.encode()).hexdigest(),minimum_reported=minimum,bank_sha256=digest,
                cumulative_columns=["donor","charts","charts_solved","colourings","colour_nodes","free_tail_nodes","capped","cache_resets","known_at_each_length","other_at_each_length"],
                totals=last[1:],rows=report_rows,witnesses=hits,
                complete_negative=len(report_rows)==end-a.start and last[6]==0 and not any(h["edges"]==target for h in hits))
    (HERE/(name+".json")).write_text(json.dumps(report,separators=(",",":"))+"\n",encoding="ascii")
    print(name,last,flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("group",choices=["q8","records","short","facet188","facet189","new189"]);p.add_argument("core",type=int)
    p.add_argument("--start",type=int,default=0);p.add_argument("--stop",type=int);p.add_argument("--step",type=int,default=1);p.add_argument("--cap",type=int,default=25000)
    p.add_argument("--harvest",action="store_true");p.add_argument("--parents",nargs="*",default=[])
    main(p.parse_args())
