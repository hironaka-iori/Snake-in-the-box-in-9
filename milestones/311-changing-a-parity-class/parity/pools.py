"""Constrain one parity to the union of two aligned donors and freely reconstruct the other."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from extend import HERE,CSC,graph,orders,labelled,valid
from unrestricted import MARK

M=HERE.parents[1]


def main(target,limit,marked,expand):
    seeds=json.loads((M/"309-rebuilding-the-missing-face/transplant/high-seeds.json").read_bytes())["seeds"]
    records=[r["vertex_sequence"] for r in json.loads((M.parent/"work/bank9.json").read_bytes())]
    pools={};intersections=[]
    for idx,r in enumerate(seeds):
        assert r["bank"]=="records"
        source=records[r["source"]["source"]]
        pi=r["axes"];shift=r["translation"]
        a={shift^sum(((v>>i)&1)<<b for i,b in enumerate(pi)) for v in source}
        b=set(r["vertices"])
        intersections.append(len(a&b))
        for parity in (0,1):
            A={v for v in a if v.bit_count()%2==parity};B={v for v in b if v.bit_count()%2==parity}
            both=A|B
            if marked:both={v for v in both if v>=32 or v in MARK}
            available=[None] if not expand else [x for x in range(512) if x not in both and x.bit_count()%2==parity and (not marked or x>=32)]
            for x in available:
                u=tuple(sorted(both if x is None else both|{x}))
                pools.setdefault(u,[]).append([idx,parity,x])
    allp=list(pools);rows=[];witness=None;cache=set()
    with TemporaryDirectory() as raw:
        w=Path(raw)
        common=(HERE/"Extensions.cs").read_text(encoding="ascii").split("    static void Extend(")[0]
        cs=w/"CombinedPool.cs";cs.write_text(common+(HERE/"Pool.cs").read_text(encoding="ascii"),encoding="ascii")
        exe=w/"pool.exe"
        subprocess.run([str(CSC),"/nologo","/optimize+",f"/out:{exe}",str(cs)],check=True)
        jobs=w/"jobs"
        jobs.write_text("".join(f"{i} "+",".join(map(str,u))+"\n" for i,u in enumerate(allp)),encoding="ascii")
        with subprocess.Popen([str(exe),str(jobs),str(target),str(limit),str(marked)],stdout=subprocess.PIPE,text=True) as proc:
            for line in proc.stdout:
                c=line.split()
                if c[0]=="P":
                    i=int(c[1]);u=set(allp[i]);stats=Counter()
                elif c[0]=="F":
                    assert stats["proposed"]==int(c[2])
                    rows.append(dict(pool=sorted(u),sources=pools[allp[i]],nodes=int(c[1]),capped=int(c[3]),hamilton=stats))
                else:
                    assert c[0]=="S"
                    D=tuple(map(int,c[1].split(","))) if len(c)>1 else ()
                    S=u-set(D);key=sum(1<<v for v in S);stats["proposed"]+=1
                    if key in cache:continue
                    cache.add(key)
                    E,single=graph(S)
                    if marked:
                        E={e:[v for v in g if v>=32 or v in MARK] for e,g in E.items()}
                        E={e:g for e,g in E.items() if g}
                        for v in single:single[v]=[b for b in single[v] if b>=32 or b in MARK]
                    need=max(0,target-2*(len(S)-1))
                    it,detail=orders(S,E,single,need,100000)
                    q=next((q for order in it for q in labelled(order,E,single,target,marked)),None)
                    stats["nodes"]+=detail["nodes"];stats["caps"]+=detail["cutoff"]
                    if q:
                        valid(q,9)
                        witness=dict(vertices=q,edges=len(q)-1,origins=pools[allp[i]],pool=sorted(u),removed=D,
                                     marked={v for v in q if v<32}==MARK)
                        print("verified",len(q)-1,flush=True);proc.terminate();break
            else:assert proc.wait()==0
    result=dict(target=target,require_marked=marked,one_extra=expand,limit=limit,aligned_intersections=intersections,
                total_pools=len(pools),completed_rows=rows,witness=witness)
    (HERE/f"pools-{target}-{limit}-marked-{int(marked)}-extra-{int(expand)}.json").write_text(json.dumps(result,separators=(",",":"))+"\n",encoding="ascii")
    print(len(pools),len(rows),sum(r["nodes"] for r in rows),sum(r["capped"] for r in rows),bool(witness))


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    for k in ("target","limit"):ap.add_argument(k,type=int)
    ap.add_argument("--marked",action="store_true");ap.add_argument("--expand",action="store_true")
    main(**vars(ap.parse_args()))
