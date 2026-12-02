"""Count new-facet joins in independent, bounded pairs of source and target intervals."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

from recuts import EARLIER, HERE, ROUND, census, closure, fields, filehash, read, save, sources


def native_code():
    code=census.NATIVE.read_text(encoding="utf8")
    changes=[
        ("static int Threshold;","static int Threshold, TargetFirst, TargetLast;"),
        ("foreach(var f in Forests) foreach(var p in Choices(f,h))",
         "foreach(var f in Forests) if(f.Id>=TargetFirst && f.Id<TargetLast) foreach(var p in Choices(f,h))"),
        ("ReadForests(args[0]);","ReadForests(args[0]); TargetFirst=int.Parse(args[6]); TargetLast=int.Parse(args[7]);"),
        ("ExactContacts++;",'''ExactContacts++;
            Output.WriteLine("{\\"contact_from\\":"+From.F.Id+",\\"contact_to\\":"+To.F.Id+
                ",\\"xor\\":"+shift+",\\"axes\\":["+string.Join(",",Orders[index])+"]}");'''),
        ("foreach(Foot opt in Choices(f,1)) Compare(opt,one[Signature(opt)],true);",
         "foreach(Foot opt in Choices(f,1)) { List<Foot> bucket; if(one.TryGetValue(Signature(opt),out bucket)) Compare(opt,bucket,true); }")]
    for before,after in changes:
        assert code.count(before)==1
        code=code.replace(before,after)
    return code


def bounds(a,b,width):
    return [(i,min(b,i+width)) for i in range(a,b,width)]


def trial(points,source,target,minimum,tmp,exe):
    blocks=sorted({source,target})
    ids=[i for lo,hi in blocks for i in range(lo,hi)]
    # Local order preserves global order for the equal-endpoint symmetry.
    sa=ids.index(source[0]);ta=ids.index(target[0])
    sz=source[1]-source[0];tz=target[1]-target[0]
    inp=tmp/"sites";out=tmp/"matches"
    with inp.open("w",encoding="ascii") as f:
        for i in ids:
            print(",".join(map(str,points[i])),file=f)
    subprocess.run([exe,inp,str(minimum),out,str(sa),str(sz),"census",str(ta),str(ta+tz)],check=True)
    summary=None;rows=[];contacts=[]
    with out.open("rb") as f:
        for line in f:
            r=json.loads(line)
            if "threshold" in r:
                assert summary is None
                summary=r;continue
            if "contact_from" in r:
                a,b=r.pop("contact_from"),r.pop("contact_to")
                assert sa<=a<sa+sz and ta<=b<ta+tz
                r["from"],r["to"]=ids[a],ids[b]
                occupied=set(points[ids[b]])|{256+(r["xor"]^sum(1<<k for j,k in enumerate(r["axes"]) if v>>j&1)) for v in points[ids[a]]}
                assert len(occupied)>minimum
                near={u:[u^(1<<j) for j in range(9) if u^(1<<j) in occupied] for u in occupied}
                assert all(len(n) in (1,2) for n in near.values()) and sum(len(n)==1 for n in near.values())==2
                unseen=set(occupied);path_vertices=None;cycles=[]
                while unseen:
                    root=unseen.pop();stack=[root];size=0;ends=0
                    while stack:
                        v=stack.pop();size+=1;ends+=int(len(near[v])==1)
                        for u in near[v]:
                            if u in unseen:
                                unseen.remove(u);stack.append(u)
                    if ends:
                        assert ends==2 and path_vertices is None
                        path_vertices=size
                    else:
                        cycles.append(size)
                r["path_vertices"],r["cycle_lengths"]=path_vertices,sorted(cycles)
                contacts.append(r);continue
            assert summary is None and sa<=r["from"]<sa+sz and ta<=r["to"]<ta+tz
            r["from"]=ids[r["from"]];r["to"]=ids[r["to"]]
            census.verify(r,points,minimum)
            rows.append(r)
    assert [summary[k] for k in ("first","last_exclusive","forests","threshold")]==[sa,sa+sz,len(ids),minimum]
    assert len(contacts)==summary["exact_contacts"] and summary["solutions"]==sum(r["count"] for r in rows)
    assert sum(not r["cycle_lengths"] for r in contacts)==summary["solutions"]
    return {k:summary[k] for k in census.ADDITIVE if k!="h2"},rows,contacts


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--level",type=int,required=True)
    p.add_argument("--first-new",type=int)
    p.add_argument("--target",type=int,required=True)
    p.add_argument("--width",type=int,default=9000)
    p.add_argument("--start",type=int,default=0)
    p.add_argument("--stop",type=int)
    p.add_argument("--seconds",type=int,default=650)
    args=p.parse_args()
    assert args.level>1 and args.target>=189 and args.width>0
    points,known,first=sources(args.level)
    suffix=""
    if args.first_new is not None:
        assert args.first_new==22526 and args.target==189 and args.level>=2
        first=args.first_new;suffix="-from-"+str(first)
        known={r["normal_word"] for r in read(EARLIER/"closure-census-7.json")["witnesses"]}
    stamp=closure.fingerprint(points)
    code=native_code();hashes={"facets":stamp,"native_patch":sha256(code.encode("utf8")).hexdigest()}
    groups=bounds(0,first,args.width)+bounds(first,len(points),args.width)
    jobs=[(a,b) for a in groups for b in groups if max(a[0],b[0])>=first]
    folder=HERE/f"returns-{args.level}-{args.target}-{args.width}{suffix}";folder.mkdir(exist_ok=True)
    last=len(jobs) if args.stop is None else min(len(jobs),args.stop)
    assert 0<=args.start<=last<=len(jobs)
    started=monotonic()
    with TemporaryDirectory() as work:
        tmp=Path(work);src=tmp/"restricted.cs";exe=tmp/"joins.exe"
        src.write_text(code,encoding="utf8")
        compiler=Path("C:/Windows/Microsoft.NET/Framework64/v4.0.30319/csc.exe")
        subprocess.run([compiler,"/nologo","/optimize+",f"/out:{exe}",src],check=True)
        for i in range(args.start,last):
            a,b=jobs[i];f=folder/f"pair-{i:04}.json"
            if f.exists():
                continue
            if monotonic()-started>=args.seconds:
                break
            counts,rows,contacts=trial(points,a,b,args.target,tmp,exe)
            save(f,dict(source=a,target=b,inputs=hashes,counts=counts,paths=rows,exact_contacts=contacts))
            print(i+1,"/",len(jobs),counts["solutions"],"placements",flush=True)
    totals=Counter();shapes={};cycle_counts=Counter();longest_disconnected_path=0
    for i,(a,b) in enumerate(jobs):
        f=folder/f"pair-{i:04}.json"
        if not f.exists():
            print("Unfinished, first missing tile",i,flush=True);return
        part=read(f)
        assert [list(a),list(b)]==[part["source"],part["target"]] and part["inputs"]==hashes
        totals.update(part["counts"])
        for r in part["exact_contacts"]:
            cycle_counts[len(r["cycle_lengths"])]+=1
            if r["cycle_lengths"]:
                longest_disconnected_path=max(longest_disconnected_path,r["path_vertices"]-1)
        for row in part["paths"]:
            assert a[0]<=row["from"]<a[1] and b[0]<=row["to"]<b[1]
            census.verify(row,points,args.target)
            w=row["normal_word"]
            if w in shapes:shapes[w]["count"]+=row["count"]
            else:shapes[w]=row
    fresh={w:r for w,r in shapes.items() if w not in known}
    assert sum(r["count"] for r in shapes.values())==totals["solutions"]
    primary=ROUND/f"probe-{args.level}-{args.target}-summary.json"
    if not suffix and primary.exists():
        d=read(primary)
        assert d["input_hash"]==stamp and d["first_new"]==first and d["complete"]
        assert d["counts"][-1][3:]==[totals[k] for k in ("matched_footprints","exact_contacts","solutions")]
        assert Counter({int(k):v for k,v in d["new_paths"].items()})==Counter(len(w) for w in fresh)
    ancestry=None
    if suffix:
        expected={};stages={};subtotal=Counter()
        for level in range(2,args.level+1):
            stage=ROUND/f"level-{level}.json.gz"
            meta={};stage_count=0
            for k,r in fields(stage):
                if k=="paths":
                    w=census.normal(r["path"])
                    assert w not in expected
                    expected[w]=[level,stage_count,r["path"]];stage_count+=1
                elif k!="facets":
                    meta[k]=r
            assert meta["level"]==level and meta["target"]==189 and meta["complete"]
            assert meta["start"]==0 and meta["stop"]==meta["input_size"]
            if level==args.level:
                assert meta["input_hash"]==stamp and meta["input_size"]==len(points)
            for k,value in zip(("matched_footprints","exact_contacts","solutions"),meta["counts"][-1][3:]):
                subtotal[k]+=value
            stages[level]=filehash(stage)
        assert set(shapes)==set(fresh)==set(expected)
        assert dict(subtotal)=={k:totals[k] for k in subtotal}
        for w,(level,row,q) in expected.items():
            shapes[w]["primary"]=[level,row]
            shapes[w]["primary_to_independent"]=census.identifying_map(q,shapes[w]["path"])
        ancestry=dict(level_sha256=stages,summed_crossing_counts=dict(subtotal))
    save(HERE/f"return-census-{args.level}-{args.target}{suffix}.json",
         dict(inputs=hashes,input_size=len(points),first_new=first,source_target_tiles=len(jobs),
              totals=dict(totals),primary_sha256=filehash(primary) if not suffix and primary.exists() else None,
              distinct_by_length=dict(Counter(len(w) for w in shapes)),new_by_length=dict(Counter(len(w) for w in fresh)),
              cycle_counts=dict(cycle_counts),longest_path_component_in_disconnected_placements=longest_disconnected_path,
              primary_stages=ancestry,paths=list(shapes.values())))
    print(dict(totals),len(shapes),"shapes,",len(fresh),"outside preceding snake catalogue",flush=True)


if __name__=="__main__":
    main()
