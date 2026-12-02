"""Reorder one parity of a 187-edge parent after changing its vertex support."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

HERE = Path(__file__).resolve().parent
M = HERE.parents[1]
OLD = M / "300-recutting-188/free"
sys.path.insert(0, str(OLD))
from lift import CSC, graph, orders, shape, valid

MARK = {v for v in range(32) if 434365980 >> v & 1}


def labelled(order, pairs, single, target, marked):
    parity = order[0].bit_count() % 2
    if marked and {v for v in order if v < 32} != {v for v in MARK if v.bit_count()%2 == parity}:
        return
    choices = [pairs[tuple(sorted((v,w)))] for v,w in zip(order,order[1:])]
    ends = [single[order[0]], single[order[-1]]]
    needed = {v for v in MARK if v.bit_count()%2 != parity} if marked else set()
    if marked:
        for group in choices+ends:
            if len(needed.intersection(group)) > 1:
                return
        if needed.difference(v for group in choices+ends for v in group):
            return
    def legal(group):
        required = sorted(needed.intersection(group))
        return required or [v for v in group if v>=32 or not marked]
    chosen = [legal(g) for g in choices]
    if not all(chosen):
        return
    left,right = [legal(g) for g in ends]
    q = left[:1] + [order[0]]
    for group,w in zip(chosen,order[1:]):
        q.extend((group[0],w))
    q.extend(right[:1])
    if len(q) > target:
        assert not marked or {v for v in q if v<32}==MARK
        yield q


def main(target,profiles,per_family,seconds):
    src = M / "309-rebuilding-the-missing-face/facets/seeds-185-target-185.json"
    paths = [r["vertices"] for r in json.loads(src.read_bytes())["witnesses"] if r["edges"]==187]
    counts = Counter()
    families, witnesses, seen = [], {}, set()
    stop = None
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        old = (OLD/"Support.cs").read_text(encoding="ascii")
        assert old.count("if(s<95||s>97") == 1
        cs = work/"Support310.cs"
        cs.write_text(old.replace("if(s<95||s>97","if(s<94||s>97"),encoding="ascii")
        exe = work/"support.exe"
        subprocess.run([str(CSC),"/nologo","/optimize+",f"/out:{exe}",str(cs)],check=True)
        data = work/"paths"
        data.write_text("".join(",".join(map(str,p))+"\n" for p in paths),encoding="ascii")
        end = monotonic()+seconds
        with subprocess.Popen([str(exe),str(data),profiles,str(per_family),"310",str(target)],stdout=subprocess.PIPE,text=True) as proc:
            for line in proc.stdout:
                cols = line.split()
                if cols[0]=="F":
                    families.append(list(map(int,cols[1:])))
                else:
                    assert cols[0]=="C"
                    i,offset,drop,*added = map(int,cols[1:])
                    support = set(paths[i][offset::2])
                    if drop>=0:
                        support.remove(drop)
                    support.update(added)
                    key = sum(1 << v for v in support)
                    counts["passed"]+=1
                    if key not in seen:
                        seen.add(key)
                        pairs,single = graph(support)
                        need = max(0,target-2*(len(support)-1))
                        orderings,stats = orders(support,pairs,single,need,20000)
                        found = False
                        for order in orderings:
                            counts["orders"]+=1
                            for marked in (True,False):
                                for q in labelled(order,pairs,single,target,marked):
                                    exact_mark = {v for v in q if v<32}==MARK
                                    if len(q)<=192 and not exact_mark:
                                        continue
                                    k = shape(q)
                                    if k not in witnesses:
                                        valid(q,9)
                                        witnesses[k] = dict(edges=len(q)-1,vertices=q,seed=i,offset=offset,
                                                            removed=drop,inserted=added,marked=exact_mark)
                                        print("verified",len(q)-1,"marked",exact_mark,flush=True)
                                    found=True
                                    if len(q)>=193:
                                        stop = "record"
                            if found or stop:
                                break
                        counts["search_nodes"]+=stats["nodes"]
                        counts["node_caps"]+=stats["cutoff"]
                if stop or monotonic()>=end:
                    stop = stop or "time"
                    if proc.poll() is None: proc.terminate()
                    break
            else:
                assert proc.wait() == 0
    result = dict(target=target,profiles=profiles,per_family=per_family,parents=len(paths),seconds_limit=seconds,
                  complete_native=stop is None,reason=stop,counts=counts,distinct_survivors=len(seen),families=families,witnesses=list(witnesses.values()))
    output = HERE / f"target-{target}-{profiles.replace(':','x').replace(',','-')}-cap-{per_family}.json"
    output.write_text(json.dumps(result,separators=(",",":"))+"\n",encoding="ascii")
    print(len(families),sum(r[-2] for r in families),counts,len(witnesses),flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("target",type=int)
    ap.add_argument("profiles")
    ap.add_argument("per_family",type=int)
    ap.add_argument("seconds",type=int)
    main(**vars(ap.parse_args()))
