"""Retain the sites of one seed parity outside a coordinate face; redraw both parity classes."""
import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from unrestricted import HERE,CSC,MARK,graph,labelled,orders,sources,valid


def main(group,width,start,number,minimum,limit,face):
    paths=sources(group)
    supports=list(dict.fromkeys(tuple(sorted(p[s::2])) for p in paths for s in (0,1)))
    target=len(paths[0])
    findings=[]
    witness=None
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        program=(HERE/"ParityExtensions.cs").read_text(encoding="ascii")
        # A path of exactly target edges has one of two parity support sizes.
        # The count limit per starting set only bounds this construction pass.
        program=program.replace("static long branches;","static long branches; static long cap;")
        program=program.replace("branches++;","if(branches>=cap)return; branches++;")
        program=program.replace("for(int i=first;i<candidates.Length;i++)",
                                "if(size>=(target+2)/2)return; for(int i=first;i<candidates.Length && branches<cap;i++)")
        program=program.replace("target=int.Parse(args[1]);","target=int.Parse(args[1]);cap=long.Parse(args[2]);")
        cs=work/"Regional.cs";cs.write_text(program,encoding="ascii")
        exe=work/"regional.exe"
        subprocess.run([str(CSC),"/nologo","/optimize+",f"/out:{exe}",str(cs)],check=True)
        for ix in range(start,min(start+number,len(supports))):
            a=supports[ix]
            removed={}
            for axes in combinations(range(9),width):
                free=sum(1<<k for k in axes)
                slices={}
                for v in a:
                    if face and v<32:continue
                    slices.setdefault(v&~free,[]).append(v)
                for val,D in slices.items():
                    if len(D)>=minimum:removed.setdefault(tuple(D),(free,val))
            sets=list(removed)
            jobs=work/"jobs"
            with jobs.open("w",encoding="ascii") as f:
                for j,D in enumerate(sets):print(j,",".join(str(v) for v in a if v not in D),file=f)
            seen=set();counts=Counter();by_loss=Counter();max_actual=0
            with subprocess.Popen([str(exe),str(jobs),str(target),str(limit)],stdout=subprocess.PIPE,text=True) as proc:
                for line in proc.stdout:
                    cols=line.split()
                    if cols[0]=="P":D=sets[int(cols[1])];mask_a=set(a)-set(D)
                    elif cols[0]=="F":
                        cost=int(cols[1]);counts["finished_rows"]+=1;counts["limited_rows"]+=int(cost>=limit)
                        counts["branches"]+=cost
                    else:
                        assert cols[0]=="S"
                        added=tuple(map(int,cols[1].split(","))) if len(cols)>1 else ()
                        S=mask_a.union(added)
                        actual=len(set(a)-S);max_actual=max(max_actual,actual)
                        if actual<minimum or face and any(v<32 and v not in MARK for v in added):continue
                        key=sum(1<<v for v in S)
                        if key in seen:continue
                        seen.add(key);by_loss[actual]+=1
                        E,single=graph(S)
                        if face:
                            E={e:[v for v in labels if v>=32 or v in MARK] for e,labels in E.items()}
                            E={e:g for e,g in E.items() if g}
                            for v in single:single[v]=[b for b in single[v] if b>=32 or b in MARK]
                        need=max(0,target-2*(len(S)-1))
                        it,stats=orders(S,E,single,need,50000)
                        q=next((q for order in it for q in labelled(order,E,single,target,face)),None)
                        counts["hamilton_nodes"]+=stats["nodes"];counts["hamilton_caps"]+=stats["cutoff"]
                        if q is not None:
                            valid(q,9)
                            assert mask_a.issubset(q)
                            witness=dict(edges=len(q)-1,vertices=q,source_support=ix,omitted=sorted(set(a)-set(q)),
                                         added=sorted(S-set(a)),free_axes=removed[D][0],fixed_value=removed[D][1],
                                         marked={v for v in q if v<32}==MARK)
                            print("verified",len(q)-1,witness["marked"],flush=True)
                            proc.terminate();break
                else:assert proc.wait()==0
            findings.append(dict(source=ix,total_regions=len(removed),counts=counts,decisions_by_loss=by_loss,
                                 greatest_observed_loss=max_actual))
            if witness:break
    report=dict(group=group,face=face,dimension_of_region=width,minimum_actual_omissions=minimum,limit=limit,
                target=target,cases=findings,witness=witness)
    suffix="-marked" if face else ""
    (HERE/f"regional-{group}-{width}-{start}-{start+len(findings)}-{minimum}-{limit}{suffix}.json").write_text(json.dumps(report,separators=(",",":"))+"\n",encoding="ascii")
    print(len(findings),sum(r["counts"]["finished_rows"] for r in findings),bool(witness),flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("group",choices=["records","marked"])
    for k in ("width","start","number","minimum","limit"):ap.add_argument(k,type=int)
    ap.add_argument("--face",action="store_true")
    main(**vars(ap.parse_args()))
