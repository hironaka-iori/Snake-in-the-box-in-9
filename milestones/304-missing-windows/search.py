"""Count exceptions to the archived local words in a candidate snake."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CSC = Path("C:/Windows/Microsoft.NET/Framework64/v4.0.30319/csc.exe")


def normal(steps):
    labels={}
    return "".join(str(labels.setdefault(a,len(labels))) for a in steps)


def run(a):
    source = HERE/"Search.cs"
    from importlib.util import module_from_spec,spec_from_file_location
    spec=spec_from_file_location("word_sources",HERE.parent/"302-local-arm-words/enumerate.py")
    prior=module_from_spec(spec);spec.loader.exec_module(prior)
    donors,bankfile=prior.bank(a.dimension,"outside" if a.dimension==8 else "all")
    target=99 if a.dimension==8 else 192
    if a.save_from is None:a.save_from=target-1
    words=[normal(x^y for x,y in zip(q,q[1:])) for q in donors]
    archive={min(w,normal(w[::-1])) for w in words}
    windows={normal(w[i:i+a.k]) for seq in words for w in (seq,seq[::-1]) for i in range(len(w)-a.k+1)}
    end=min(a.stop or len(windows),len(windows))
    assert 0<=a.start<end and 0<=a.misses<a.save_from-a.k
    with TemporaryDirectory() as name:
        work=Path(name);exe=work/"window.exe"
        (work/"bank").write_text("\n".join(words)+"\n",encoding="ascii")
        subprocess.run([CSC,"/nologo","/optimize+",f"/out:{exe}",source],check=True)
        native=[exe,work/"bank",a.k,a.misses,target,a.save_from,a.nodes,a.start,end,work/"out",a.dimension]
        subprocess.run(list(map(str,native)),check=True)
        lines=(work/"out").read_text().splitlines()
    paths={};new=[];by_cost=Counter()
    result=dict(dimension=a.dimension,k=a.k,maximum_missing=a.misses,record_from=a.save_from,target=target,
                start=a.start,stop=end,node_budget=a.nodes,source_sha256=sha256(source.read_bytes()).hexdigest(),
                archive_sha256=sha256(bankfile.read_bytes()).hexdigest())
    for line in lines:
        parts=line.split();tag=parts[0]
        if tag=="TOTAL":
            roots,states,done,nodes,left,hit=map(int,parts[1:])
            assert roots==len(windows)
            result.update(roots=roots,overlap_states=states,complete_roots=done,visited=nodes,
                          left_visits=left,complete=done==end-a.start,hit_cost=hit)
        elif tag in ("LEVELS","COSTS"):
            result[tag.lower()]=list(map(int,parts[1].split(",")))
        else:
            assert tag=="PATH"
            cost,root=map(int,parts[1:3]);w=parts[3];n=len(w)
            assert normal(w)==w and a.save_from<=n<=target
            missing=[i for i in range(n-a.k+1) if normal(w[i:i+a.k]) not in windows]
            assert len(missing)==cost<=a.misses
            q=[0]
            for axis in w:q.append(q[-1]^(1<<int(axis)))
            positions={v:i for i,v in enumerate(q)}
            assert len(q)==len(positions) and all(0<=v<1<<a.dimension for v in q)
            assert all(abs(i-positions.get(v^(1<<j),i))<=1 for i,v in enumerate(q) for j in range(a.dimension))
            key=min(w,normal(w[::-1]))
            assert key not in paths
            paths[key]=cost;by_cost[n,cost]+=1
            if key not in archive:
                row=dict(edges=n,missing_window_positions=missing,first_recorded_window_root=root,vertices=q)
                new.append(row)
                if n==192 and a.dimension==9:(HERE/"longer-snake.json").write_text(json.dumps(row)+"\n")
    result.update(archived_donor_paths=len(paths.keys() & archive),new_paths=new,
                  by_length_and_cost=[[n,c,count] for (n,c),count in sorted(by_cost.items())])
    if a.dimension==9 and result["complete"] and a.start==0 and end==len(windows):
        assert archive<=paths.keys()
    out=HERE/f"q{a.dimension}-k{a.k}-missing{a.misses}-{a.start}-{end}-{a.nodes}-from{a.save_from}.json"
    out.write_text(json.dumps(result,separators=(",",":"))+"\n")
    print(out.name,result["visited"],result["complete_roots"],result["by_length_and_cost"],flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("k",type=int);p.add_argument("misses",type=int)
    p.add_argument("--save-from",type=int)
    p.add_argument("--dimension",type=int,choices=[8,9],default=9)
    p.add_argument("--nodes",type=int,default=0);p.add_argument("--start",type=int,default=0)
    p.add_argument("--stop",type=int)
    run(p.parse_args())
