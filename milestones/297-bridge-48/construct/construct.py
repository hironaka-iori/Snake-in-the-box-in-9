"""Search for a 192-edge completion through 48 using archived and unrestricted arms."""
import argparse
import csv
from hashlib import sha256
import io
import json
from pathlib import Path
import random
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

HERE=Path(__file__).resolve().parent
MILES=HERE.parent.parent
ROOT=MILES.parent
LAST=MILES/"296-escaping-inherited-prefixes"
PREV=MILES/"295-short-connectors"
sys.path.insert(0,str(LAST))
from witness_audit import check_path, masks, read, shape
from moved_splice import compatibility
from splice_arm import BIT, HOOD, blocked

CSC=Path("C:/Windows/Microsoft.NET/Framework64/v4.0.30319/csc.exe")
FULL=(1<<512)-1
NB=[m^BIT[v] for v,m in enumerate(HOOD)]
LOW=[sum(BIT[v] for v in range(512) if not v&(1<<d)) for d in range(9)]
EVEN=sum(BIT[v] for v in range(512) if v.bit_count()%2==0)


def sources():
    with ZipFile(ROOT/"work/record_snakes.csv.zip") as archive:
        raw=archive.read("snakes_dim9_190.csv")
    expected=read(MILES/"244-190-path-construction/results.json")["member_sha256"]
    assert sha256(raw).hexdigest()==expected
    rows=list(csv.DictReader(io.StringIO(raw.decode("utf8"))))
    short=[("190-"+str(i),list(map(int,r["vertices"].split()))) for i,r in enumerate(rows)]
    long=[("191-"+str(i),r["vertex_sequence"]) for i,r in enumerate(read(ROOT/"work/bank9.json"))]
    assert len(short)==1042 and len(long)==131
    return short+long


def seeds():
    cores=read(PREV/"connectors.json")["classes"]
    core,=[r["path"] for r in cores.values() if len(r["path"])==81 and r["occurrences"][0]["interior"]==[48]]
    paths={}
    for file in ("rebuild-targeted.json","rebuild-gaps.json"):
        for key,row in read(LAST/file)["bridges"]["48"]["best"].items():
            paths.setdefault(tuple(row["path"]),file+":"+key)
    parts=[{},{}]
    for path,name in paths.items():
        check_path(path)
        i=path.index(core[0])
        if list(path[i:i+len(core)])!=core:
            path=path[::-1]
            i=path.index(core[0])
        assert list(path[i:i+len(core)])==core
        for s,p in enumerate((path[:i+1][::-1],path[i+len(core)-1:])):
            parts[s][p]=dict(kind="seed",source=name)
    return core,parts


def letters(path):
    return [(v^w).bit_length()-1 for v,w in zip(path,path[1:])]


def normal(seq):
    m={}
    return [m.setdefault(x,len(m)) for x in seq]


def native(core,initial,archive,args,ranked_masks=None):
    native_file=HERE/"archive_arms.cs"
    banks=[{},{}]
    with TemporaryDirectory(prefix="snake297-arms-") as tmp:
        work=Path(tmp)
        exe=work/"arms.exe"
        subprocess.run([str(CSC),"/nologo","/optimize+","/out:"+str(exe),str(native_file)],check=True)
        word_file=work/"words.txt"
        word_file.write_text("\n".join("".join(map(str,letters(p))) for _,p in archive)+"\n",encoding="ascii")
        data=[core]+[[s,*p] for s,bank in enumerate(initial) for p in sorted(bank)]
        input_file=work/"input.txt"
        input_file.write_text("\n".join(" ".join(map(str,line)) for line in data)+"\n",encoding="ascii")
        out=work/"generated.txt"
        cmd=[exe,word_file,input_file,out,args.queries,args.occurrences,args.maps,args.pool,args.seed]
        if ranked_masks is not None:
            single=sorted({(s,p) for l,r in ranked_masks for s,p,other in ((0,l,r),(1,r,l))
                           if p and not other})
            file=work/"unilateral.txt"
            file.write_text("\n".join(" ".join(map(str,(s,*p))) for s,p in single)+"\n",encoding="ascii")
            cmd.append(file)
        process=subprocess.run(list(map(str,cmd)),check=True,stdout=subprocess.PIPE,text=True)
        stats=process.stdout.strip().splitlines()
        for line in stats:print(line,flush=True)
        for l in out.read_text(encoding="ascii").splitlines():
            s,w,index,k,join,*raw=map(int,l.split())
            p=tuple(raw)
            assert p[0]==(core[0] if s==0 else core[-1])
            desc=dict(kind="fresh",junction=join)
            if w>=0:
                name,q=archive[w//2]
                source=q[::-1] if w%2 else q
                order=(core[::-1] if s==0 else core)+list(p[1:])
                piece=order[len(core)-1+join-k:]
                refsize=len(piece)
                assert refsize>k and normal(letters(piece))==normal(letters(source[index:index+refsize]))
                desc.update(kind="archive",donor=name,reverse=bool(w%2),source_edge=index,matched_edges=k)
            for trim in range(min(args.trims+1,len(p))):
                q=p[:len(p)-trim]
                banks[s].setdefault(q,dict(desc,outer_trim=trim))
    for s in range(2):
        for p,desc in initial[s].items():
            for n in range(1,len(p)+1):
                banks[s][p[:n]]=dict(desc,outer_trim=len(p)-n)
    return banks,stats


def flood(tip,forbidden):
    available=FULL & ~forbidden
    reached=BIT[tip]
    front=reached
    while front:
        neighbours=0
        for i,mask in enumerate(LOW):
            shift=1<<i
            neighbours|=((front&mask)<<shift)|((front&~mask)>>shift)
        front=neighbours&available&~reached
        reached|=front
    same=(reached & (EVEN if tip.bit_count()%2==0 else FULL^EVEN)).bit_count()
    return min(2*same,2*(reached.bit_count()-same)+1)-1


def free_arm(anchor,obstacles,cut,budget,required,rng):
    path=[anchor]
    best=(anchor,)
    nodes=0
    def visit(v,closed):
        nonlocal nodes,best
        if nodes>=budget:return
        nodes+=1
        d=len(path)-1
        if d in cut and tuple(path[1:]) in cut[d]:return
        if len(path)>len(best):
            best=tuple(path)
            if len(best)-1>=required:return
        if d%6==0 and d+flood(v,closed)<=len(best)-1:return
        choices=NB[v]&~closed
        next_closed=closed|HOOD[v]
        moves=[]
        while choices:
            b=choices&-choices
            choices-=b
            u=b.bit_length()-1
            moves.append((rng.random()*5+(NB[u]&~next_closed).bit_count(),u))
        for _,w in sorted(moves,reverse=True):
            path.append(w)
            visit(w,next_closed)
            path.pop()
            if len(best)-1>=required or nodes>=budget:return
    visit(anchor,obstacles)
    return best,nodes


def add_unrestricted(core,banks,forbidden,args):
    rng=random.Random(args.seed+297)
    stats=[]
    for side in (1,0):
        fixed=core[1:] if side==1 else core[:-1]
        base=blocked(fixed)
        anchor=core[0] if side==1 else core[-1]
        candidates=sorted(banks[side],key=lambda p:(-len(p),p))
        trials=[]
        seen={}
        for p in candidates:
            if len(p)<19:break
            # For long fixed arms, favour diverse tips and inner attachments.
            key=(p[1:9],p[-1])
            seen[key]=seen.get(key,0)+1
            if seen[key]>2:continue
            cuts={}
            for left,right in forbidden:
                own,opp=(right,left) if side==1 else (left,right)
                if p[1:1+len(own)]==own:
                    cuts.setdefault(len(opp),set()).add(opp)
            if 0 in cuts:continue
            trials.append((p,cuts))
            if len(trials)==args.free_arms:break
        total=limited=0
        reached=0
        for p,cuts in trials:
            obstacles=base|blocked(p[1:])
            q,n=free_arm(anchor,obstacles,cuts,args.free_nodes,192-(len(core)-1)-(len(p)-1),rng)
            total+=n
            reached+=1
            limited+=n==args.free_nodes
            banks[1-side].setdefault(q,dict(kind="unrestricted",fixed_side=side,fixed=list(p)))
            if len(p)+len(q)+len(core)-3>=192:break
        stats.append(dict(fixed_side=side,arms=reached,visited=total,budget_reached=limited))
    return stats


def winners(core,banks,grouped,raw,archive):
    result={}
    for key,(l,r) in compatibility(banks,grouped).items():
        path=list(l[:0:-1])+core+list(r[1:])
        check_path(path)
        counts={source:sum(len(a)<len(l) and len(b)<len(r) and
                l[1:len(a)+1]==a[::-1] and r[1:len(b)+1]==b for a,b in pairs)
                for source,pairs in raw.items()}
        edges=len(path)-1
        assert all(n==0 or edges<(192 if s=="patterns192" else 191) for s,n in counts.items())
        if key in ("escaped191","escaped192"):
            assert all(not n for s,n in counts.items() if s!="patterns192" or key=="escaped192")
        matches=[tag for tag,q in archive if len(q)==len(path) and shape(q)==shape(path)]
        result[key]=dict(edges=edges,arm_lengths=[len(l)-1,len(r)-1],path=path,
                         origins=[banks[0][l],banks[1][r]],contained_masks=counts,archive_matches=matches)
    return result


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--queries",type=int,default=1800)
    parser.add_argument("--occurrences",type=int,default=120)
    parser.add_argument("--maps",type=int,default=8)
    parser.add_argument("--pool",type=int,default=450)
    parser.add_argument("--trims",type=int,default=6)
    parser.add_argument("--free-arms",type=int,default=75)
    parser.add_argument("--free-nodes",type=int,default=3500)
    parser.add_argument("--seed",type=int,default=297)
    parser.add_argument("--output",default="archive-regrowth.json")
    args=parser.parse_args()
    core,initial=seeds()
    archive=sources()
    raw=masks()[48]
    grouped={"escaped191":{(a[::-1],b) for s,pairs in raw.items() if s!="patterns192" for a,b in pairs},
             "escaped192":{(a[::-1],b) for a,b in raw["patterns192"]}}
    banks,stats=native(core,initial,archive,args)
    before=winners(core,banks,grouped,raw,archive)
    print("Archive regrowth",{k:v["edges"] for k,v in before.items()},flush=True)
    dfs=add_unrestricted(core,banks,grouped["escaped191"]|grouped["escaped192"],args)
    best=winners(core,banks,grouped,raw,archive)
    result=dict(settings=vars(args),bridge=48,archives={"190":1042,"191":131},native=stats,free=dfs,
                bank_sizes=list(map(len,banks)),before_unrestricted=before,best=best)
    (HERE/args.output).write_text(json.dumps(result,separators=(",",":"))+"\n",encoding="utf8")
    print("With unrestricted arms",{k:v["edges"] for k,v in best.items()},flush=True)
