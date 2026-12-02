"""Search for a record by recombining donor segments, then extending both tips freely."""
import argparse
import csv
from hashlib import sha256
import io
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]
ROOT=M.parent
CSC=Path("C:/Windows/Microsoft.NET/Framework64/v4.0.30319/csc.exe")


def read(path):
    return json.loads(path.read_bytes())


def save(path,value):
    tmp=path.with_suffix(".tmp")
    tmp.write_text(json.dumps(value,separators=(",",":"))+"\n",encoding="ascii")
    tmp.replace(path)


def directed(seq):
    labels={}
    return "".join(str(labels.setdefault(s,len(labels))) for s in seq)


def steps(q):
    return [(x^y).bit_length()-1 for x,y in zip(q,q[1:])]


def shape(q):
    w=steps(q)
    return min(directed(w),directed(reversed(w)))


def verify(q,dim):
    pos={v:i for i,v in enumerate(q)}
    assert len(pos)==len(q) and all(0<=v<1<<dim for v in q)
    assert all((x^y).bit_count()==1 for x,y in zip(q,q[1:]))
    assert all(abs(i-pos.get(v^(1<<j),i))<=1 for i,v in enumerate(q) for j in range(dim))


def bank(group):
    if group=="outside8":
        parents=read(M/"248-rooted-arm-capacity/parents.json")["rows"]
        rows={str(r["donor_index"]):r["path"] for r in parents if r["edges"]==96 and r["donor_index"] not in (15,16,17)}
        return 8,98,rows,{shape(q) for q in rows.values()}
    records={f"191:{i}":r["vertex_sequence"] for i,r in enumerate(read(ROOT/"work/bank9.json"))}
    with ZipFile(ROOT/"work/record_snakes.csv.zip") as z:
        data=csv.DictReader(io.StringIO(z.read("snakes_dim9_190.csv").decode()))
        near={f"190:{i}":list(map(int,r["vertices"].split())) for i,r in enumerate(data)}
    all_donors={**records,**near}
    if group=="all":rows=all_donors
    elif group=="nonlocal":
        known14=set()
        for p in records.values():
            s=steps(p)
            for w in (s,s[::-1]):
                for i in range(len(w)-13):known14.add(directed(w[i:i+14]))
        rows={k:p for k,p in near.items() if any(directed(steps(p[i:i+15])) not in known14 for i in range(len(p)-14))}
    else:rows=near
    return 9,192,rows,{shape(q) for q in all_donors.values()}


def locate(q,table,terminal):
    n=len(q)-1;word=directed(steps(q))
    for donor,p in table.items():
        s=steps(p)
        for i in ((0,len(s)-n) if terminal else range(len(s)-n+1)):
            part=s[i:i+n]
            for rev,w in ((False,part),(True,part[::-1])):
                if directed(w)!=word:continue
                seg=p[i:i+n+1]
                if rev:seg=seg[::-1]
                pmap=dict(zip(w,steps(q)));assert len(set(pmap.values()))==len(pmap)
                dim=8 if donor.isdigit() else 9
                unused=iter(sorted(set(range(dim))-set(pmap.values())))
                perm=[pmap[a] if a in pmap else next(unused) for a in range(dim)]
                def image(v):return sum(1<<b for a,b in enumerate(perm) if v>>a&1)
                shift=image(seg[0])^q[0]
                assert [image(v)^shift for v in seg]==q
                return dict(donor=donor,start=i,reverse=rev,permutation=perm,shift=shift)
    raise ValueError("Missing donor segment")


def run(a):
    dim,limit,donors,archive=bank(a.group)
    record=limit-2
    splits=sorted(set(map(int,a.left.split(","))))
    assert all(0<x<a.base for x in splits) and a.base<=limit
    out=HERE/f"{a.group}-{a.mode}-{a.base}";out.mkdir(exist_ok=True)
    source=(M/"301-arbitrary-cut-arms/Replay.cs").read_text()
    source=source.replace("class Replay {","partial class Replay {")
    old='''if(shapes.Add(key)) {
                words.WriteLine(least+" "+key+" "+String.Join(",",q));words.Flush();
            }'''
    assert source.count(old)==1
    source=source.replace(old,"ExtendCore(q,key);")
    with TemporaryDirectory() as tmp:
        w=Path(tmp);c=w/"Base.cs";c.write_text(source)
        keys=w/"known";keys.write_text("\n".join(sorted(archive)))
        rows=w/"input";rows.write_text("".join(",".join(map(str,p))+"\n" for p in donors.values()))
        exe=w/"regrow.exe"
        subprocess.run([CSC,"/nologo","/optimize+","/main:RegrowMain",f"/out:{exe}",c,HERE/"Regrow.cs"],check=True)
        subprocess.run(list(map(str,[exe,rows,keys,dim,a.base,limit,record,",".join(map(str,splits)),out,a.mode])),check=True)
    configs=[]
    for f in sorted(out.glob("*.txt")):
        info={}
        counts,matched,fresh=(list(map(int,l.split())) for l in f.read_text().splitlines())
        info.update(zip(("terminal_length","arbitrary_length","terminal_shapes","arbitrary_shapes","pairs","shell_pass","candidates",
                         "partial_permutations","placements","expanded","cache_resets","free_visits"),counts))
        info.update(known={record+i:x for i,x in enumerate(matched)},other={record+i:x for i,x in enumerate(fresh)},examples=[])
        for line in f.with_suffix(".paths").read_text().splitlines():
            l,s,t,r,key,path=line.split();l,s,t,r=map(int,(l,s,t,r));q=list(map(int,path.split(",")))
            verify(q,dim);assert len(q)==l+s+t+r+1 and key==shape(q)
            known=key in archive
            row=dict(edges=len(q)-1,vertices=q,known=known,free_ends=[l,r])
            if (not known and len(q)-1>=limit-1) or len(info["examples"])==0:
                row["terminal_source"]=locate(q[l:l+s+1],donors,a.mode=="terminal")
                row["arbitrary_source"]=locate(q[l+s:l+s+t+1],donors,False)
            if dim==9 and len(q)==193:save(HERE.parent/"longer-snake.json",row)
            info["examples"].append(row)
        info["complete"]=counts[4]==counts[2]*counts[3]
        configs.append(info)
    result=dict(group=a.group,mode=a.mode,dimension=dim,target=limit,base=a.base,donors=len(donors),cuts=configs,
                source_sha256=sha256((HERE/"Regrow.cs").read_bytes()).hexdigest(),
                permutation_sha256=sha256(source.encode()).hexdigest())
    save(out.with_suffix(".json"),result)
    print(out.name,[(s["terminal_length"],s["placements"],s["known"],s["other"]) for s in configs],flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("group",choices=["all","near","nonlocal","outside8"]);p.add_argument("base",type=int)
    p.add_argument("left");p.add_argument("--mode",choices=["terminal","all"],default="terminal")
    run(p.parse_args())
