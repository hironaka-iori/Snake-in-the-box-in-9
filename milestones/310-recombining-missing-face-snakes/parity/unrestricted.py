"""Search all larger snakes retaining a prescribed portion of either donor parity."""
import argparse
from collections import Counter
import json
from itertools import combinations
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from supports import CSC, HERE, M, MARK, graph, orders, labelled, valid


def sources(group):
    if group=="records":
        return [r["vertex_sequence"] for r in json.loads((M.parent/"work/bank9.json").read_bytes())]
    return [r["vertices"] for r in json.loads((M/"309-rebuilding-the-missing-face/facets/seeds-185-target-185.json").read_bytes())["witnesses"] if r["edges"]==187]


def main(group,omissions,start,number,face=False):
    donors=sources(group)
    target=len(donors[0])
    parents={}
    for i in range(start,min(start+number,len(donors))):
        for parity in (0,1):
            original=sorted(donors[i][parity::2])
            for deleted in combinations(original,omissions):
                keep=tuple(v for v in original if v not in deleted)
                if face and any(v<32 for v in deleted):continue
                parents.setdefault(keep,[]).append([i,parity,*deleted])
    supports=list(parents)
    checked={}
    families=[]
    totals=Counter()
    witness=None
    with TemporaryDirectory() as raw:
        work=Path(raw)
        exe=work/"extensions.exe"
        subprocess.run([str(CSC),"/nologo","/optimize+",f"/out:{exe}",str(HERE/"ParityExtensions.cs")],check=True)
        jobs=work/"required"
        jobs.write_text("".join(f"{i} "+",".join(map(str,a))+"\n" for i,a in enumerate(supports)),encoding="ascii")
        with subprocess.Popen([str(exe),str(jobs),str(target)],stdout=subprocess.PIPE,text=True) as proc:
            for rawline in proc.stdout:
                col=rawline.strip().split()
                if col[0]=="P":
                    idx,neutral,single,pool=map(int,col[1:])
                    base=supports[idx]
                    row=dict(source_occurrences=parents[base],neutral=neutral,singletons=single,pool=pool)
                elif col[0]=="F":
                    row.update(branches=int(col[1]),degree_survivors_by_additions=list(map(int,col[2].split(","))))
                    families.append(row)
                    totals["subset_branches"]+=row["branches"]
                    if len(families)%1000==0:print("completed",len(families),totals,flush=True)
                else:
                    assert col[0]=="S"
                    added=list(map(int,col[1].split(","))) if len(col)>1 else []
                    S=set(base).union(added)
                    mask=sum(1<<v for v in S)
                    if mask in checked:continue
                    if face and {v for v in S if v<32}!={v for v in MARK if (v.bit_count()^base[0].bit_count())%2==0}:
                        continue
                    E,single=graph(S)
                    if face:
                        E={pair:[b for b in labels if b>=32 or b in MARK] for pair,labels in E.items()}
                        E={pair:labels for pair,labels in E.items() if labels}
                        for v in single:single[v]=[b for b in single[v] if b>=32 or b in MARK]
                    need=max(0,target-2*(len(S)-1))
                    it,stats=orders(S,E,single,need,200000)
                    q=next((q for order in it for q in labelled(order,E,single,target,face)),None)
                    checked[mask]=stats["nodes"]
                    totals["hamilton_nodes"]+=stats["nodes"]
                    totals["hamilton_caps"]+=stats["cutoff"]
                    if q is not None:
                        valid(q,9)
                        assert set(base)<=set(q) and len(q)>target
                        witness=dict(edges=len(q)-1,vertices=q,source=parents[base][0],additions=added)
                        print("verified",len(q)-1,flush=True)
                        proc.terminate()
                        break
            else:
                assert proc.wait()==0
    assert witness or len(families)==len(parents)
    report=dict(group=group,marked_face=face,allowed_omissions=omissions,start=start,stop=min(start+number,len(donors)),target=target,
                distinct_required=len(parents),surviving_final_supports=len(checked),totals=totals,
                families=families,witness=witness)
    suffix="-face" if face else ""
    file=HERE/f"all-{group}-omit-{omissions}-{start}-{report['stop']}{suffix}.json"
    file.write_text(json.dumps(report,separators=(",",":"))+"\n",encoding="ascii")
    print(len(parents),len(checked),totals,flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("group",choices=["records","marked"])
    for field in ("omissions","start","number"):ap.add_argument(field,type=int)
    ap.add_argument("--face",action="store_true")
    main(**vars(ap.parse_args()))
