"""Run bounded facet searches or replay their binary certificates."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PREV = HERE.parent.parent/"297-bridge-48"
sys.path.insert(0,str(PREV))
from patch_audit import CSC, bank, valid


def last(file):
    if not file.exists():
        return {}
    return {v["id"]: v for v in map(json.loads,file.read_bytes().splitlines())}


def main(args):
    group, target = args.group, args.target
    donors = bank(group)
    catalogue_file = PREV/f"faces-{group}.json"
    catalogue = json.loads(catalogue_file.read_bytes())
    ledger = HERE/f"{group}-{target}.jsonl"
    rows = last(ledger)
    chosen = list(range(len(catalogue)))[args.start:None if args.count is None else args.start+args.count]
    if args.ids:
        chosen = [int(v) for v in args.ids.split(",")]
    assert len(chosen) == len(set(chosen)) and all(0 <= i < len(catalogue) for i in chosen)
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        exe = work/"worker.exe"
        if args.mode == "audit":
            subprocess.run([str(CSC),"/nologo","/optimize+",f"/out:{exe}",str(PREV/"patch_audit.cs")],check=True)
            ds = list(donors)
            data, trees = work/"paths",work/"trees"
            data.write_text("".join(" ".join(map(str,donors[n][1]))+"\n" for n in ds),encoding="ascii")
            counts = Counter()
            node_sum = 0
            with trees.open("w",encoding="ascii") as out:
                for i in chosen:
                    if str(i) not in rows:
                        continue
                    r=rows[str(i)]
                    name,axis,side=catalogue[i][0]
                    d,p=donors[name]
                    assert [name,axis,side]==r["frozen"] and r["target"]==target
                    counts[r["status"]]+=1
                    if r["status"]=="excluded":
                        print(ds.index(name),d,1<<axis,(1-side)<<axis,target,r["tree"],i,file=out)
                        node_sum+=r["nodes"]
                    if r["status"]=="witness":
                        q=r["path"]; valid(q,d)
                        assert len(q)>=target+1 and {v for v in p if v>>axis&1==side}=={v for v in q if v>>axis&1==side}
            n,nodes,propagated,early=map(int,subprocess.check_output([str(exe),str(data),str(trees)],text=True).split())
            assert (n,nodes)==(counts["excluded"],node_sum)
            report=dict(group=group,target_edges=target,statuses=counts,tree_nodes=nodes,propagated_nodes=propagated,
                        earlier_contradictions=early,ledger_sha256=sha256(ledger.read_bytes()).hexdigest(),
                        catalogue_sha256=sha256(catalogue_file.read_bytes()).hexdigest(),checked_classes=[i for i in chosen if str(i) in rows])
            dest=HERE/(args.output or f"{group}-{target}-audit.json")
            dest.write_text(json.dumps(report,indent=2)+"\n",encoding="utf8")
            print(n,"exclusions independently checked,",nodes,"tree nodes")
            return
        prior = last(PREV/f"face-{group}.jsonl")
        done = {r["representative"] for r in prior.values() if r["target"]<=target and
                r["status"] in ("excluded","capacity","endpoints","cycle")}
        subprocess.run([str(CSC),"/nologo","/optimize+",f"/out:{exe}",str(HERE/"EndpointSearch.cs")],check=True)
        data=work/"jobs"
        with data.open("w",encoding="ascii") as out:
            for i in chosen:
                row=rows.get(str(i),{})
                if (not args.include_prior and i in done or row.get("status") in ("excluded","witness")
                        or row.get("limit",0)>=args.nodes):
                    continue
                name,axis,side=catalogue[i][0]
                d,p=donors[name]
                print(i,d,axis,side,target,args.nodes,",".join(map(str,p)),file=out)
        counts=Counter()
        with ledger.open("a",encoding="utf8") as log, subprocess.Popen(
                [str(exe),str(data)],stdout=subprocess.PIPE,text=True,encoding="ascii") as proc:
            for line in proc.stdout:
                k,code,nodes,data=line.strip().split()
                i=int(k); name,axis,side=catalogue[i][0]; d,p=donors[name]
                status={"1":"witness","0":"open","-1":"excluded"}[code]
                result=dict(id=k,frozen=[name,axis,side],target=target,nodes=int(nodes),limit=args.nodes,status=status)
                if status=="excluded":
                    result["tree"]=data
                if status=="witness":
                    q=list(map(int,data.split(",")));valid(q,d)
                    assert len(q)>=target+1 and {v for v in p if v>>axis&1==side}=={v for v in q if v>>axis&1==side}
                    result["path"]=q
                print(json.dumps(result,separators=(",",":")),file=log,flush=True)
                counts[status]+=1
                if sum(counts.values())%50==0:print(dict(counts),flush=True)
            if proc.wait()!=0:
                raise RuntimeError("Facet search failed")
        print(dict(counts),flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("mode",choices=("solve","audit"))
    parser.add_argument("group",choices=("archive","controls"))
    parser.add_argument("--target",type=int,required=True)
    parser.add_argument("--start",type=int,default=0)
    parser.add_argument("--count",type=int)
    parser.add_argument("--ids")
    parser.add_argument("--nodes",type=int,default=2000)
    parser.add_argument("--include-prior",action="store_true")
    parser.add_argument("--output")
    main(parser.parse_args())
