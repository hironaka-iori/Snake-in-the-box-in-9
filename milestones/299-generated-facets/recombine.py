"""Enumerate archive joins, retaining distinct paths and their verified facet placements."""
import argparse,json,sys,subprocess
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
PREV=HERE.parent/"298-facet-reconstruction"/"join"
sys.path.insert(0,str(PREV))
from run import valid,CSC
from corpus import frame

def word(q):
    axes={}
    return tuple(axes.setdefault(u^v,len(axes)) for u,v in zip(q,q[1:]))


def read(p):return json.loads(p.read_bytes())


def save(p,x):
    temp=p.with_suffix(".tmp");temp.write_text(json.dumps(x,separators=(",",":"))+"\n",encoding="utf8");temp.replace(p)


def sections(q):
    for a in range(9):
        for s in (0,1):
            runs=[];gap=True
            for v in q:
                if v>>a&1!=s:gap=True;continue
                if gap:runs.append([]);gap=False
                runs[-1].append((v&((1<<a)-1))|((v>>(a+1))<<a))
            yield a,s,frame(runs)


def search(args):
    base=read(PREV/"extended.json")
    shapes=[r["points"] for r in base]
    expanded=args.target!=189 or args.generation>1
    if expanded:shapes.extend(r["points"] for r in read(HERE/args.new))
    unknown=args.first_new if args.first_new is not None else (len(base) if expanded else 0)
    assert 0<=unknown<=len(shapes)
    hi=min(len(shapes),args.start+args.count)
    chosen={};info=[];complete=False
    with TemporaryDirectory() as temp:
        w=Path(temp);src=w/"inputs";exe=w/"join.exe";known=w/"old"
        with src.open("w",encoding="ascii") as f:
            for i,sites in enumerate(shapes):print(i,*sites,file=f)
        def textword(q):return "".join(map(str,min(word(q),word(q[::-1]))))
        if args.limit:
            from zipfile import ZipFile
            import csv,io
            with ZipFile(HERE.parents[1]/"work/record_snakes.csv.zip") as z:raw=z.read("snakes_dim9_190.csv")
            seq=[list(map(int,r["vertices"].split())) for r in csv.DictReader(io.StringIO(raw.decode()))]
            seq.extend(r["vertex_sequence"] for r in read(HERE.parents[1]/"work/bank9.json"))
            words={textword(q) for q in seq}
            if args.target==189:words.update(textword(r["path"]) for r in read(PREV/"extended-189-harvest64.json")["distinct_snakes"])
            if args.target==189 and args.generation>1:
                for ledger in HERE.glob("joins-189-*.json"):
                    words.update(textword(r["path"]) for r in read(ledger)["paths"])
            known.write_text("\n".join(sorted(words)),encoding="ascii")
        subprocess.run([str(CSC),"/nologo","/optimize+",f"/out:{exe}",str(PREV/"forest_join.cs")],check=True)
        cmd=[exe,src,8,args.target,192,-1,"census",unknown,args.limit,known,args.start,hi]
        with subprocess.Popen(list(map(str,cmd)),stdout=subprocess.PIPE,text=True) as proc:
            for line in proc.stdout:
                t=line.split()
                if t[0]=="PATH":
                    a,b,code,shift=map(int,t[1:5]);q=list(map(int,t[5].split(",")));valid(q,9)
                    axes=[(code>>(3*(7-j)))&7 for j in range(8)]
                    assert sorted(axes)==list(range(8)) and len(q)>args.target
                    assert set(q)=={shift^sum(((v>>j)&1)<<k for j,k in enumerate(axes)) for v in shapes[a]}|{v+256 for v in shapes[b]}
                    if args.target!=189 or len(q)==190 or len(q)>=193:
                        chosen[textword(q)]=dict(first=a,second=b,axes=axes,shift=shift,path=q)
                    if len(q)>=193:save(HERE/"longer-snake.json",dict(path=q,edges=len(q)-1))
                elif t[0]=="PART":info.append(list(map(int,t[1:])))
                elif t[0] in ("DONE","STOP"):complete=t[0]=="DONE"
                else:raise ValueError(line)
            if proc.wait():raise RuntimeError("Incomplete native run")
    name=f"joins-{args.target}-{args.start}-{hi}-{args.limit}.json"
    if args.generation>1:name=f"g{args.generation}-"+name
    inputs=[PREV/"extended.json"]
    if expanded:inputs.append(HERE/args.new)
    save(HERE/name,dict(start=args.start,end=hi,target=args.target,first_new=unknown,complete=complete,counts=info,
                        input_sha256={p.name:sha256(p.read_bytes()).hexdigest() for p in inputs},
                        paths=list(chosen.values())))
    print(name,len(chosen),complete,info[-1:] or "",flush=True)


def extract():
    original={bytes(r["points"]) for r in read(PREV/"extended.json")}
    old=read(PREV/"descent.json")["new_classes"]
    catalogue={bytes(r["points"]):dict(points=r["points"],previous=i) for i,r in enumerate(old)}
    parents={};sources={}
    for file in sorted(HERE.glob("joins-189-*.json")):
        for n,r in enumerate(read(file)["paths"]):
            q=r["path"];assert len(q)==190
            k=min(word(q),word(q[::-1]))
            if k in parents:continue
            parents[k]=q;sources[k]=[file.name,n]
            for a,s,points in sections(q):
                if points not in original and points not in catalogue:
                    catalogue[points]=dict(points=list(points),source=[*sources[k],a,s])
    save(HERE/"new.json",list(catalogue.values()))
    earlier={min(word(q),word(q[::-1])) for r in read(PREV/"extended-189-harvest64.json")["distinct_snakes"] for q in [r["path"]]}
    save(HERE/"sample.json",dict(distinct_parents=len(parents.keys()|earlier),beyond_first_64=len(parents.keys()-earlier),
                                previous_facets=len(old),outside_original=len(catalogue),additional=len(catalogue)-len(old)))
    print(read(HERE/"sample.json"))


def second_generation():
    base=read(PREV/"extended.json")
    first=read(HERE/"new.json")
    known={bytes(r["points"]) for r in base+first}
    distinct=set()
    new=[]
    for ledger in sorted(HERE.glob("g2-joins-189-*.json")):
        for i,r in enumerate(read(ledger)["paths"]):
            q=r["path"]
            key=min(word(q),word(q[::-1]))
            if key in distinct:continue
            distinct.add(key)
            for a,s,points in sections(q):
                if points not in known:
                    new.append(dict(points=list(points),source=[ledger.name,i,a,s]))
                    known.add(points)
    save(HERE/"generation2.json",first+new)
    save(HERE/"generation2-counts.json",dict(parents=len(distinct),extra_facets=len(new),entire_catalogue=len(known)))
    print(read(HERE/"generation2-counts.json"))


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("mode",choices=["search","extract","second"]);p.add_argument("--target",type=int,default=192)
    p.add_argument("--start",type=int,default=0);p.add_argument("--count",type=int,default=100000);p.add_argument("--limit",type=int,default=0)
    p.add_argument("--new",default="new.json");p.add_argument("--generation",type=int,default=1)
    p.add_argument("--first-new",type=int);a=p.parse_args()
    if a.mode=="extract":extract()
    elif a.mode=="second":second_generation()
    else:search(a)
