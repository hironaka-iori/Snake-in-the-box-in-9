"""Replay all compatible tail sizes, using the local-word automaton and balanced endpoint growth."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
ROUND=HERE.parent
ORIGINAL=ROUND.parent/"300-recutting-188/arms/Stitched.cs"
ROOT=ROUND.parents[1]
CSC=Path("C:/Windows/Microsoft.NET/Framework64/v4.0.30319/csc.exe")


def labels(steps):
    pairs={}
    return "".join(str(pairs.setdefault(x,len(pairs))) for x in steps)


def audit(args):
    bank=ROOT/"work/bank9.json"
    paths=[r["vertex_sequence"] for r in json.loads(bank.read_bytes())]
    archive=set();patterns=set()
    for q in paths:
        steps=[u^v for u,v in zip(q,q[1:])]
        archive.add(min(labels(steps),labels(steps[::-1])))
        for seq in (steps,steps[::-1]):
            for j in range(len(seq)-args.k+1):patterns.add(labels(seq[j:j+args.k]))
    code=ORIGINAL.read_text()
    edits={
        "if(edges==target) {witness=true;return false;}":"if(edges==target) {Balanced.Core(vertices,edges);return true;}",
        "ReadPatterns(args[0]);":"for(int j=0;j<9;j++) axisOf[1<<j]=j; Balanced.Init(args[9]); ReadPatterns(args[0]);",
        "if(args.Length>9){":"if(args.Length>10){",
        'output.WriteLine("VISITS "+visits);':'Balanced.Finish();output.WriteLine("VISITS "+visits);',
        "static int patternEdges, orderSeed;":"static int[] axisOf=new int[512]; static int patternEdges, orderSeed;",
        """                int offset=orderSeed==0?0:(int)((uint)(orderSeed+17*edges+31*rootIndex)%9);
                for(int o=0;o<9;o++) {
                    int j=orderSeed==0?o:(o+offset)%9;
                    if((available&(1<<j))==0)continue;""":
        """                while(available!=0) {
                    int bit=available&-available;available-=bit;int j=axisOf[bit];"""
    }
    for a,b in edits.items():
        assert code.count(a)==1
        code=code.replace(a,b)
    stop=min(args.stop or len(patterns),len(patterns))
    with TemporaryDirectory() as d:
        tmp=Path(d);src=tmp/"Core.cs";exe=tmp/"replay.exe";inp=tmp/"patterns";control=tmp/"empty"
        cores=tmp/"cores";tails=tmp/"tails"
        src.write_text(code);inp.write_text("\n".join(sorted(patterns))+"\n");control.write_text("")
        subprocess.run([CSC,"/nologo","/optimize+",f"/out:{exe}",src,HERE/"Balanced.cs"],check=True)
        result=subprocess.run(list(map(str,[exe,inp,control,cores,args.start,stop,args.middle,193,0,0,tails])))
        assert result.returncode in (0,19)
        high=set();counts={};totals=None
        for line in tails.read_text().splitlines():
            fields=line.split()
            if fields[0]=="PATH":
                w=fields[1];q=[0]
                for c in w:q.append(q[-1]^(1<<int(c)))
                for i,v in enumerate(q):
                    for j,u in enumerate(q[:i]):
                        distance=(v^u).bit_count()
                        assert distance>0 and (distance==1)==(i==j+1)
                assert any(all(labels(w[x:x+args.k]) in patterns for x in range(i,i+args.middle-args.k+1))
                           for i in range(len(w)-args.middle+1))
                if len(w)==192:
                    (ROUND/"longer-snake.json").write_text(json.dumps(dict(path=q,word=w,method="balanced tails"))+"\n")
                    print("verified 192-edge snake",flush=True)
                    return
                high.add(w)
            elif fields[0]=="TOTAL":totals=list(map(int,fields[1:]))
            else:
                assert fields[0]=="SPLIT"
                n,i,count=map(int,fields[1:]);counts.setdefault(n,{})[i]=count
        assert result.returncode==0 and totals is not None
        visits=next(int(l.split()[1]) for l in cores.read_text().splitlines() if l.startswith("VISITS "))
    full=args.start==0 and stop==len(patterns)
    if full:
        primary=next(p for p in ROUND.glob(f"k{args.k}-middle{args.middle}-left192-budget*.json")
                     if json.loads(p.read_bytes())["complete"])
        prior=json.loads(primary.read_bytes());assert high==set(prior["archive_191"]) and high<=archive
        assert totals==[prior["directed_cores"],prior["expanded_cores"]]
        for n,splits in counts.items():
            assert all(v==prior["placements"][str(i)][n-190] for i,v in splits.items())
    record=dict(k=args.k,middle=args.middle,start=args.start,stop=stop,roots=len(patterns),full=full,
                local_enumeration_visits=visits,directed_cores=totals[0],unoriented_cores=totals[1],
                distinct_high=len(high),archive_191=len(high&archive),placements=counts,
                source_hashes={p.name:sha256(p.read_bytes()).hexdigest() for p in (ORIGINAL,HERE/"Balanced.cs",bank)})
    if full:record["primary"]=primary.name
    (HERE/f"k{args.k}-middle{args.middle}-{args.start}-{stop}.json").write_text(json.dumps(record,separators=(",",":"))+"\n")
    print("balanced replay",args.k,args.middle,totals,"191",sum(counts[191].values()),len(high),"192",sum(counts[192].values()),flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("k",type=int);p.add_argument("middle",type=int)
    p.add_argument("--start",type=int,default=0);p.add_argument("--stop",type=int)
    audit(p.parse_args())
