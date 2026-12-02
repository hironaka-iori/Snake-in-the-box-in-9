"""Rebuild a free middle after translating or permuting one terminal run."""
import argparse
from collections import Counter
import csv
from hashlib import sha256
import io
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile


HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
CSC=Path("C:/Windows/Microsoft.NET/Framework64/v4.0.30319/csc.exe")


def key(q):
    steps=[x^y for x,y in zip(q,q[1:])]
    def directed(s):
        t={}
        return bytes(t.setdefault(x,len(t)) for x in s)
    return min(directed(steps),directed(reversed(steps)))


def banks(group):
    if group=="q8":
        path=ROOT/"milestones/248-rooted-arm-capacity/parents.json"
        rows=[r for r in json.loads(path.read_bytes())["rows"] if r["edges"]==96]
        published=ROOT/"milestones/276-partners-of-optimal-arms/input-arms.json"
        reference=json.loads(published.read_bytes())["published"]["Carlson"]["geometric_vertices"]
        return [r["path"] for r in rows],[r["donor_index"] for r in rows],{key(reference):"Carlson"},path,8
    longbank=ROOT/"work/bank9.json"
    bank=ROOT/"work/record_snakes.csv.zip"
    longs=[r["vertex_sequence"] for r in json.loads(longbank.read_bytes())]
    with ZipFile(bank) as raw:
        rows=csv.DictReader(io.StringIO(raw.read("snakes_dim9_190.csv").decode()))
        short=[list(map(int,r["vertices"].split())) for r in rows]
    refs={key(q):[len(q)-1,i] for bag in (short,longs) for i,q in enumerate(bag)}
    assert len(refs)==1173
    donors=longs if group=="records" else short
    return donors,list(range(len(donors))),refs,longbank if group=="records" else bank,9


def main(a):
    donors,ids,refs,bank,dim=banks(a.group)
    end=min(a.stop or len(donors),len(donors));assert 0<=a.start<end
    target=a.target or (192 if dim==9 else 98)
    maxarm=(149 if a.group=="records" else 159) if target==192 and dim==9 else len(donors[0])-1
    assert 0<a.min_arm<=maxarm and 2<=a.low<=a.high<target-2
    name=f"{a.group}-{target}-w{a.low}-{a.high}-arm{a.min_arm}-swap{a.swaps}-{a.start}-{end}-cap{a.per_pair}-{a.budget}"
    if a.moved:name+="-moved"
    if a.blocks:name+="-blocks"
    with TemporaryDirectory() as raw:
        work=Path(raw);exe=work/"slide.exe";result=work/"results"
        (work/"donors").write_text("\n".join(",".join(map(str,q)) for q in donors)+"\n",encoding="ascii")
        subprocess.run([CSC,"/nologo","/optimize+",f"/out:{exe}",HERE/"Slide.cs",HERE/"Blocks.cs"],check=True)
        args=[exe,work/"donors",dim,target,maxarm,a.low,a.high,a.min_arm,a.swaps,a.per_pair,a.budget,a.start,end,result,
              "moved" if a.moved else "all","blocks" if a.blocks else "plain"]
        subprocess.run(list(map(str,args)),check=True)
        lines=result.read_text().splitlines()
    widths={};found=[];seen=set();types=Counter();example={};donor_count=None
    for line in lines:
        p=line.split()
        if p[0]=="TOTAL":donor_count,nodes,graphs=map(int,p[1:]);continue
        if p[0]=="BLOCKS":block_counts=list(map(int,p[1:]));continue
        if p[0]=="WIDTH":
            width=int(p[1]);widths[width]=list(map(int,p[2:]));continue
        assert p[0]=="PATH"
        idx,i,j,shift,x,y=map(int,p[1:7]);q=list(map(int,p[7].split(",")))
        n=len(q)-1; donor=donors[idx]
        def image(v):
            if x>=0 and ((v>>x)^(v>>y))&1:v^=(1<<x)|(1<<y)
            return v^shift
        arm_right=len(donor)-1-j;bridge=n-i-arm_right
        assert q[:i+1]==donor[:i+1] and q[i+bridge:]==[image(v) for v in donor[j:]]
        if a.moved:assert q[i+bridge:]!=donor[j:]
        assert n in (target-2,target) and a.low<=target-i-arm_right<=a.high
        pos={v:k for k,v in enumerate(q)}
        assert len(pos)==n+1 and all(0<=v<1<<dim for v in q)
        assert all((v^z).bit_count()==1 for v,z in zip(q,q[1:]))
        assert all(abs(k-pos.get(v^(1<<axis),k))<=1 for k,v in enumerate(q) for axis in range(dim))
        word=key(q);assert word not in seen;seen.add(word)
        row=dict(edges=n,donor=ids[idx],cut=[i,j],bridge_edges=bridge,permuted_axes=[x,y],translation=shift,
                 archive=refs.get(word),vertices=q)
        types[n,word in refs]+=1
        if word not in refs or dim==8 and n==98:found.append(row)
        example.setdefault(n,row)
        if dim==9 and n>=192:(HERE.parent/"longer-snake.json").write_text(json.dumps(row)+"\n")
    assert donor_count is not None
    report=dict(group=a.group,dimension=dim,donors=[a.start,end],donors_completed=donor_count,target=target,
                widths_requested=[a.low,a.high],minimum_arm=a.min_arm,maximum_arm=maxarm,maximum_transpositions=a.swaps,
                per_pair_cap=a.per_pair,node_budget=a.budget,visits=nodes,residual_graphs=graphs,
                complete=(donor_count==end-a.start and not any(row[5] for row in widths.values())),
                width_columns=["separated_arm_pairs","admissible_distance","both_tips_open","residual_capacity",
                               "visits","partial","complete_residual_searches","target_placements","placements_two_shorter"],
                widths=widths,distinct=[[n,known,c] for (n,known),c in sorted(types.items())],
                examples=example,other_witnesses=found,bank_sha256=sha256(bank.read_bytes()).hexdigest(),
                require_moved_suffix=a.moved,block_reduction=a.blocks,
                block_exclusions=block_counts[0],pruned_branch_vertices=block_counts[1],multiblock_cases=block_counts[2],
                block_source_sha256=sha256((HERE/"Blocks.cs").read_bytes()).hexdigest(),
                source_sha256=sha256((HERE/"Slide.cs").read_bytes()).hexdigest())
    (HERE/(name+".json")).write_text(json.dumps(report,separators=(",",":"))+"\n")
    print(name,report["complete"],nodes,report["distinct"],sum(v[5] for v in widths.values()),flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("group",choices=["q8","records","short"])
    p.add_argument("low",type=int);p.add_argument("high",type=int);p.add_argument("--target",type=int)
    p.add_argument("--min-arm",type=int,default=1);p.add_argument("--swaps",type=int,choices=[0,1],default=0)
    p.add_argument("--start",type=int,default=0);p.add_argument("--stop",type=int)
    p.add_argument("--per-pair",type=int,default=0);p.add_argument("--budget",type=int,default=0)
    p.add_argument("--moved",action="store_true");p.add_argument("--blocks",action="store_true")
    main(p.parse_args())
