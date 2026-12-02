"""Determine upper and lower lengths when all 94 sites on one seed parity are compulsory."""
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from supports import CSC, HERE, M, graph, labelled, orders, valid


def main(start, count):
    source=M/"309-rebuilding-the-missing-face/facets/seeds-185-target-185.json"
    donors=[r["vertices"] for r in json.loads(source.read_bytes())["witnesses"] if r["edges"]==187]
    groups={}
    for i,p in enumerate(donors):
        for offset in (0,1):
            support=tuple(sorted(p[offset::2]))
            groups.setdefault(support,[]).append([i,offset])
    selected=list(groups)[start:start+count]
    output=[]
    with TemporaryDirectory() as temp:
        work=Path(temp)
        exe=work/"dominating.exe"
        subprocess.run([str(CSC),"/nologo","/optimize+",f"/out:{exe}",str(HERE/"Dominating.cs")],check=True)
        data=work/"supports"
        data.write_text("".join(f"{i} "+",".join(map(str,s))+"\n" for i,s in enumerate(selected)),encoding="ascii")
        with subprocess.Popen([str(exe),str(data),"188"],stdout=subprocess.PIPE,text=True) as proc:
            for raw in proc.stdout:
                line=raw.strip().split()
                if line[0]=="P":
                    i,singles,pool=map(int,line[1:])
                    base=selected[i]
                    row=dict(support=base,donors=groups[base],singleton_labels=singles,possible_outside=pool,
                             search_nodes=0,order_caps=0,by_new_vertices=Counter(),best=187,witness=donors[groups[base][0][0]])
                elif line[0]=="F":
                    row.update(subset_branches=int(line[1]),degree_survivors=list(map(int,line[2].split(","))))
                    output.append(row)
                    print(start+len(output)-1,row["best"],row["subset_branches"],row["degree_survivors"],row["order_caps"],flush=True)
                else:
                    assert line[0]=="S"
                    added=list(map(int,line[1].split(","))) if len(line)>1 else []
                    S=set(base).union(added)
                    if 2*len(S)<=row["best"]:
                        continue
                    pairs,single=graph(S)
                    for need in range(2,-1,-1):
                        size=2*(len(S)-1)+need
                        if size<=row["best"]:break
                        iterator,stats=orders(S,pairs,single,need,250000)
                        order=next(iterator,None)
                        row["search_nodes"]+=stats["nodes"]
                        row["order_caps"]+=stats["cutoff"]
                        if order is None: continue
                        q=next(labelled(order,pairs,single,size,False))
                        valid(q,9)
                        assert set(base).issubset(q) and len(q)>row["best"]+1
                        row.update(best=len(q)-1,witness=q)
                        print("verified",row["best"],"retaining parity",start+i,flush=True)
                        break
                    row["by_new_vertices"][len(added)]+=1
            assert proc.wait()==0
    assert len(output)==len(selected)
    result=dict(distinct_original_supports=len(groups),start=start,examined=len(output),cases=output)
    (HERE/f"dominating-{start}-{len(output)}.json").write_text(json.dumps(result,separators=(",",":"))+"\n",encoding="ascii")


if __name__=="__main__":
    main(int(sys.argv[1]),int(sys.argv[2]))
