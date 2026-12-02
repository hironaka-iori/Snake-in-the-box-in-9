"""Apply unrestricted parity reconstruction to the 96-to-98 construction in the eight-cube."""
import argparse
from itertools import combinations
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from unrestricted import CSC,HERE,M,graph,orders
from supports import valid


def main(maxloss):
    donors=[r for r in json.loads((M/"248-rooted-arm-capacity/parents.json").read_bytes())["rows"] if r["edges"]==96]
    report=[]
    with TemporaryDirectory() as tmp:
        w=Path(tmp);cs=w/"Eight.cs";exe=w/"eight.exe"
        code=(HERE/"ParityExtensions.cs").read_text(encoding="ascii")
        cs.write_text(code.replace("512","256").replace("j<9","j<8"),encoding="ascii")
        subprocess.run([str(CSC),"/nologo","/optimize+",f"/out:{exe}",str(cs)],check=True)
        for r in donors:
            for pos in (0,1):
                base=tuple(sorted(r["path"][pos::2]))
                history=[];hit=None
                for loss in range(maxloss+1):
                    holes=list(combinations(base,loss))
                    jobs=w/"jobs"
                    with jobs.open("w",encoding="ascii") as f:
                        for i,h in enumerate(holes):print(i,",".join(str(v) for v in base if v not in h),file=f)
                    checked=set(); done=nodes=caps=0
                    with subprocess.Popen([str(exe),str(jobs),"98"],stdout=subprocess.PIPE,text=True) as proc:
                        for line in proc.stdout:
                            c=line.split()
                            if c[0]=="P":h=holes[int(c[1])]
                            elif c[0]=="F":done+=1
                            else:
                                add=list(map(int,c[1].split(","))) if len(c)>1 else []
                                if set(add).intersection(h):continue
                                S=(set(base)-set(h))|set(add)
                                key=sum(1<<x for x in S)
                                if key in checked:continue
                                checked.add(key)
                                E,single=graph(S)
                                E={e:[b for b in g if b<256] for e,g in E.items()}
                                E={e:g for e,g in E.items() if g}
                                for v in single:single[v]=[b for b in single[v] if b<256]
                                need=max(0,98-2*(len(S)-1))
                                iterator,stats=orders(S,E,single,need,200000)
                                order=next(iterator,None)
                                nodes+=stats["nodes"];caps+=stats["cutoff"]
                                if order:
                                    q=single[order[0]][:1]+[order[0]]
                                    for a,b in zip(order,order[1:]):
                                        q.extend([E[tuple(sorted((a,b)))][0],b])
                                    q.extend(single[order[-1]][:1])
                                    valid(q,8)
                                    assert len(q)>=99 and set(base).difference(q)==set(h)
                                    hit=dict(omitted=h,added=add,edges=len(q)-1,vertices=q)
                                    proc.terminate();break
                        else:assert proc.wait()==0 and done==len(holes)
                    history.append(dict(omissions=loss,complete=done==len(holes),cases_finished=done,
                                        final_supports=len(checked),nodes=nodes,caps=caps))
                    if hit:break
                report.append(dict(donor=r["donor_index"],positions_mod_two=pos,attempts=history,witness=hit))
                print(r["donor_index"],pos,hit["omitted"] if hit else None,flush=True)
    (HERE/f"eight-through-{maxloss}.json").write_text(json.dumps(report,separators=(",",":"))+"\n",encoding="ascii")


if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("maxloss",type=int)
    main(**vars(ap.parse_args()))
