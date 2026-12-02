"""Search every parity support at a fixed number of omissions, grouped by the whole donor parity."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from math import comb
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from unrestricted import HERE, M, CSC, MARK, graph, labelled, orders, sources, valid


def main(group,loss,start,count,face):
    paths=sources(group)
    target=len(paths[0])
    parents={}
    for i,path in enumerate(paths):
        for side in (0,1):
            parents.setdefault(tuple(sorted(path[side::2])),[]).append((i,side))
    supports=list(parents)
    cases=[]
    witness=None
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        source=(HERE/"ParityExtensions.cs").read_text(encoding="ascii")
        marker="!occupied.Contains(x)"
        assert source.count(marker)==1
        source=source.replace("original=baseSet.Length;",'var omitted=new HashSet<int>(Array.ConvertAll(fields[2].Split(\',\'),int.Parse)); original=baseSet.Length;')
        source=source.replace(marker,marker+" && !omitted.Contains(x)")
        # Reject labels that cannot span the final support even when it was a
        # possible subset of a larger support. They remain in the upward search.
        insertion=source.index("    static void Search(")
        source=source[:insertion]+"""
    static bool CanSpan(int size) {
        int ends=0, ports=0, need=target-2*(size-1);
        for(int i=0;i<size;i++) {
            int v=vertices[i], n=0; bool port=false;
            for(int j=0;j<9;j++) {
                int w=v^(1<<j),mask=neighbourAxes[w];
                if(population[mask]==1){port=true;continue;}
                if(n>=2 || population[mask]!=2)continue;
                int u=w^(1<<axis[mask^(1<<j)]);
                if(n==0||peers[0]!=u)peers[n++]=u;
            }
            if(n==0)return false;
            if(port)ports++;
            if(n==1 && (++ends>2 || (need==2 && !port)))return false;
        }
        return ports>=need;
    }
"""+source[insertion:]
        source=source.replace("if(2*size>=target)","if(2*size>=target && CanSpan(size))")
        src=work/"FixedLoss.cs"
        src.write_text(source,encoding="ascii")
        exe=work/"radius.exe"
        subprocess.run([str(CSC),"/nologo","/optimize+",f"/out:{exe}",str(src)],check=True)
        for index in range(start,min(start+count,len(supports))):
            original=supports[index]
            eligible=[v for v in original if not face or v>=32]
            jobs=work/"jobs"
            with jobs.open("w",encoding="ascii") as f:
                for j,D in enumerate(combinations(eligible,loss)):
                    frozen=",".join(str(v) for v in original if v not in D)
                    print(j,frozen,",".join(map(str,D)),file=f)
            omitted=iter(combinations(eligible,loss))
            totals=Counter()
            levels=Counter()
            with subprocess.Popen([str(exe),str(jobs),str(target)],stdout=subprocess.PIPE,text=True) as proc:
                for raw in proc.stdout:
                    col=raw.strip().split()
                    if col[0]=="P":
                        D=next(omitted)
                        assert int(col[1])==totals["families"]
                    elif col[0]=="F":
                        totals["families"]+=1
                        totals["branches"]+=int(col[1])
                        for d,n in enumerate(map(int,col[2].split(","))):levels[d]+=n
                    else:
                        assert col[0]=="S"
                        new=tuple(map(int,col[1].split(","))) if len(col)>1 else ()
                        assert not set(new).intersection(original)
                        S=(set(original)-set(D))|set(new)
                        if face and any(v<32 for v in new): continue
                        E,single=graph(S)
                        if face:
                            E={e:[v for v in g if v>=32 or v in MARK] for e,g in E.items()}
                            E={e:g for e,g in E.items() if g}
                            for v in single:single[v]=[b for b in single[v] if b>=32 or b in MARK]
                        need=max(0,target-2*(len(S)-1))
                        it,stats=orders(S,E,single,need,200000)
                        q=next((q for order in it for q in labelled(order,E,single,target,face)),None)
                        totals["decisions"]+=1;totals["hamilton_nodes"]+=stats["nodes"];totals["node_caps"]+=stats["cutoff"]
                        if q is not None:
                            valid(q,9)
                            assert set(original).intersection(q)==set(original)-set(D)
                            witness=dict(vertices=q,edges=len(q)-1,source=parents[original][0],added=new,omitted=D,
                                         marked={v for v in q if v<32}==MARK)
                            print("verified",len(q)-1,"marked",witness["marked"],flush=True)
                            proc.terminate();break
                else:
                    assert proc.wait()==0 and totals["families"]==comb(len(eligible),loss)
            cases.append(dict(index=index,initial=original,sources=parents[original],totals=totals,
                              feasible_by_additions=dict(levels)))
            if witness:break
            if len(cases)%10==0: print(index,totals,flush=True)
    report=dict(group=group,first=start,number_requested=count,source_supports=len(parents),exact_omissions=loss,
                marked_required=face,target=target,engine_sha256=sha256(source.encode("ascii")).hexdigest(),cases=cases,witness=witness)
    suffix="-face" if face else ""
    file=HERE/f"radius-{group}-{loss}-{start}-{start+len(cases)}{suffix}.json"
    file.write_text(json.dumps(report,separators=(",",":"))+"\n",encoding="ascii")
    print(len(cases),sum(x["totals"]["families"] for x in cases),sum(x["totals"]["decisions"] for x in cases))


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("group",choices=["records","marked"])
    for arg in ("loss","start","count"):ap.add_argument(arg,type=int)
    ap.add_argument("--face",action="store_true")
    main(**vars(ap.parse_args()))
