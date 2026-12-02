"""Recover every 191-edge path whose one parity is a fixed distance from a record parity."""
from collections import Counter
from itertools import product
import json
from math import comb
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from extend import HERE,CSC,graph,orders,valid
M=HERE.parents[1]
sys.path.insert(0,str(M/"300-recutting-188/free"))
from lift import shape


def main(loss,start,count):
    classes=json.loads((HERE/"classes.json").read_bytes())["classes"]
    p=[r["vertex_sequence"] for r in json.loads((M.parent/"work/bank9.json").read_bytes())]
    catalogue={shape(q):i for i,q in enumerate(p)}
    supports={}
    rows=[];novel=None;totals=Counter()
    with TemporaryDirectory() as raw:
        work=Path(raw)
        source=(HERE/"Extensions.cs").read_text(encoding="ascii")
        assert source.count("if(need<=2 &&")==1 and source.count("if(2*(size+count-first)<target)")==1
        source=source.replace("if(need<=2 &&","if(size==96 && need<=2 &&")
        source=source.replace("if(2*(size+count-first)<target)","if(size>=96 || 2*(size+count-first)<target)")
        cs=work/"Equality.cs";cs.write_text(source,encoding="ascii")
        exe=work/"equality.exe"
        subprocess.run([str(CSC),"/nologo","/optimize+",f"/out:{exe}",str(cs)],check=True)
        data=work/"jobs"
        data.write_text("".join(f"{i} "+",".join(map(str,classes[i]["points"]))+"\n" for i in range(start,min(start+count,len(classes)))),encoding="ascii")
        with subprocess.Popen([str(exe),str(data),str(loss),"191","1","0"],stdout=subprocess.PIPE,text=True) as proc:
            for rawline in proc.stdout:
                c=rawline.split()
                if c[0]=="P":
                    i=int(c[1]);a=set(classes[i]["points"]);hits=set();tested=0
                elif c[0]=="F":
                    assert int(c[1])==int(c[2])==comb(96,loss) and int(c[5])==tested
                    rows.append(dict(source_class=i,omission_sets=int(c[1]),decision_occurrences=tested,record_ids=sorted(hits)))
                else:
                    assert c[0]=="S"
                    if loss:
                        D=list(map(int,c[1].split(",")));X=list(map(int,c[2].split(",")))
                        assert len(D)==len(X)==loss and not a.intersection(X)
                    else:D=X=[]
                    S=(a-set(D))|set(X);key=sum(1<<v for v in S);tested+=1
                    if key not in supports:
                        E,ends=graph(S);found=set()
                        it,stats=orders(S,E,ends,1,250000)
                        lifts=0
                        for order in it:
                            totals["hamilton_orders"]+=1
                            opts=[E[tuple(sorted((v,w)))] for v,w in zip(order,order[1:])]
                            for labels in product(*opts):
                                chain=[order[0]]
                                for b,v in zip(labels,order[1:]):chain.extend((b,v))
                                for q in ([b]+chain for b in ends[order[0]]):
                                    k=shape(q);lifts+=1
                                    if k not in catalogue:
                                        valid(q,9);novel=dict(vertices=q,edges=len(q)-1,source_class=i,omitted=D,added=X);break
                                    found.add(catalogue[k])
                                if novel:break
                                for b in ends[order[-1]]:
                                    q=chain+[b];k=shape(q);lifts+=1
                                    if k not in catalogue:
                                        valid(q,9);novel=dict(vertices=q,edges=len(q)-1,source_class=i,omitted=D,added=X);break
                                    found.add(catalogue[k])
                                if novel or lifts>=200000:break
                            if novel or lifts>=200000:break
                        totals["lifts"]+=lifts;totals["nodes"]+=stats["nodes"];totals["node_caps"]+=stats["cutoff"]
                        totals["label_caps"]+=int(lifts>=200000)
                        supports[key]=found
                    hits.update(supports[key])
                    if novel:
                        print("new 191",i,flush=True);proc.terminate();break
            else:assert proc.wait()==0
    result=dict(loss=loss,start=start,requested=count,classes_finished=rows,unique_supports=len(supports),totals=totals,
                reached_catalogue=sorted(set().union(*supports.values())) if supports else [],novel=novel)
    (HERE/f"equality-{loss}-{start}-{count}.json").write_text(json.dumps(result,separators=(",",":"))+"\n",encoding="ascii")
    print(len(rows),len(supports),totals, bool(novel),flush=True)


if __name__=="__main__":main(*map(int,sys.argv[1:]))
