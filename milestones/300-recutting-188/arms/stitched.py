"""Search Q9 paths whose consecutive transition windows occur in the 191-edge bank."""
import argparse
from collections import Counter
import csv
from hashlib import sha256
import json
import io
import random
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile

HERE=Path(__file__).resolve().parent
ROUND=HERE.parent
BANK=ROUND.parents[1]/"work/bank9.json"


def atomic(file,obj):
    tmp=file.with_suffix(".tmp")
    tmp.write_text(json.dumps(obj,separators=(",",":"))+"\n",encoding="utf8")
    tmp.replace(file)


def directed(seq):
    labels={}
    return "".join(str(labels.setdefault(x,len(labels))) for x in seq)


def normal(seq):
    return min(directed(seq),directed(seq[::-1]))


def check(q):
    index={v:i for i,v in enumerate(q)}
    assert len(q)==len(index) and all(0<=v<512 for v in q)
    assert all((a^b).bit_count()==1 for a,b in zip(q,q[1:]))
    assert all(abs(i-index.get(v^(1<<j),i))<=1 for i,v in enumerate(q) for j in range(9))


def archive_map(q,reference):
    for backwards,p in ((False,q),(True,q[::-1])):
        axes={}
        for a,b,c,d in zip(p,p[1:],reference,reference[1:]):
            i=(a^b).bit_length()-1;j=(c^d).bit_length()-1
            if axes.setdefault(i,j)!=j:break
        else:
            if len(set(axes.values()))!=len(axes):continue
            remaining=iter(sorted(set(range(9))-set(axes.values())))
            pm=[axes[j] if j in axes else next(remaining) for j in range(9)]
            def image(v):return sum(1<<k for j,k in enumerate(pm) if v>>j&1)
            shift=image(p[0])^reference[0]
            assert [image(v)^shift for v in p]==reference
            return [backwards,pm,shift]
    raise ValueError("No cube map for a reported archive match")


def long_seeds(donors,edges):
    """Store each directed seed and its longest actual forward donor continuation."""
    seeds={}
    for i,q in enumerate(donors[:131]):
        forward=[(v^w).bit_length()-1 for v,w in zip(q,q[1:])]
        for backwards in (False,True):
            steps=forward[::-1] if backwards else forward
            for j in range(len(steps)-edges+1):
                word=directed(steps[j:j+edges])
                if word in seeds and len(seeds[word][1])>=len(steps)-j:continue
                source_start=len(steps)-j-edges if backwards else j
                seeds[word]=([i,source_start,backwards],directed(steps[j:]))
    return seeds


def from_seed_file(file,edges):
    seeds={}
    for n,line in enumerate(file.read_text(encoding='ascii').splitlines(),1):
        if not line.strip():continue
        fields=line.split()
        if len(fields)>2 or any(any(c not in '012345678' for c in part) for part in fields):
            raise ValueError(f'Invalid seed or continuation on line {n}')
        word=directed(fields[0]);guide=directed(fields[1]) if len(fields)==2 else ''
        if edges is not None and len(word)!=edges or guide and not guide.startswith(word):
            raise ValueError(f'Incorrect seed length or continuation on line {n}')
        if not word or word in seeds:raise ValueError(f'Empty or repeated seed on line {n}')
        seeds[word]=([file.name,n],guide)
    return seeds


def main():
    p=argparse.ArgumentParser()
    p.add_argument("k",type=int)
    p.add_argument("--donors",choices=["records","all"],default="records")
    p.add_argument("--start",type=int,default=0)
    p.add_argument("--stop",type=int)
    p.add_argument("--target",type=int,default=192)
    p.add_argument("--record",type=int,default=191)
    p.add_argument("--nodes",type=int,default=20000000)
    p.add_argument("--per-root",type=int,default=250000)
    p.add_argument("--seed-edges",type=int)
    p.add_argument("--seed-file",type=Path)
    p.add_argument("--order-seed",type=int,default=0)
    p.add_argument("--output",type=Path,default=HERE)
    a=p.parse_args()
    assert 2<=a.k<=191 and a.k<=a.record<=a.target<=192 and a.nodes>=0 and a.per_root>=0
    raw=BANK.read_bytes();donors=[r["vertex_sequence"] for r in json.loads(raw)]
    assert len(donors)==131 and all(len(q)==192 for q in donors)
    patterns={};archives={};short_archive={}
    extra_hash=None
    if a.donors=="all":
        with ZipFile(BANK.parent/"record_snakes.csv.zip") as z:
            data=z.read("snakes_dim9_190.csv")
        extra_hash=sha256(data).hexdigest()
        donors.extend(list(map(int,r["vertices"].split())) for r in csv.DictReader(io.StringIO(data.decode())))
        assert len(donors)==1173 and all(len(q)==191 for q in donors[131:])
    for i,q in enumerate(donors):
        check(q)
        steps=[(x^y).bit_length()-1 for x,y in zip(q,q[1:])]
        if len(steps)==191:archives[normal(steps)]=i
        elif len(steps)==190:short_archive[normal(steps)]=i
        for j in range(len(steps)-a.k+1):
            window=steps[j:j+a.k]
            for reverse in (False,True):
                w=directed(window[::-1] if reverse else window)
                patterns.setdefault(w,[i,j,reverse])
    assert len(archives)==131
    patterns_order=list(patterns)
    seeded=a.seed_file is not None or a.seed_edges is not None
    if a.order_seed and not seeded:raise ValueError('A separate seed mode is required for --order-seed')
    if a.seed_edges is not None and not a.k<=a.seed_edges<=a.record:raise ValueError('Seed length outside the search range')
    seedbank=None
    if seeded:
        seedbank=from_seed_file(a.seed_file,a.seed_edges) if a.seed_file else long_seeds(donors,a.seed_edges)
        for w in seedbank:
            if not a.k<=len(w)<=a.record or any(directed(w[j:j+a.k]) not in patterns for j in range(len(w)-a.k+1)):
                raise ValueError('A seed contains a forbidden transition window or has an invalid length')
            path=[0]
            for axis in w:path.append(path[-1]^(1<<int(axis)))
            check(path)
        starts=list(seedbank)
        if a.order_seed:random.Random(a.order_seed).shuffle(starts)
    else:starts=patterns_order
    stop=len(starts) if a.stop is None else min(a.stop,len(starts))
    assert 0<=a.start<stop
    donor0=directed([x^y for x,y in zip(donors[0],donors[0][1:])])
    pattern_data=("\n".join(patterns_order)+"\n").encode("ascii")
    source=HERE/"Stitched.cs"
    with TemporaryDirectory() as folder:
        scratch=Path(folder);inp=scratch/"patterns";ref=scratch/"donor";results=scratch/"output"
        inp.write_bytes(pattern_data);ref.write_text(donor0,encoding="ascii")
        exe=scratch/"windows.exe"
        cs=Path("C:/Windows/Microsoft.NET/Framework64/v4.0.30319/csc.exe")
        subprocess.run([cs,"/nologo","/optimize+",f"/out:{exe}",source],check=True)
        cmd=[exe,inp,ref,results,str(a.start),str(stop),str(a.target),str(a.record),str(a.nodes),str(a.per_root)]
        if seeded:
            seed_data=''.join(w+' '+seedbank[w][1]+'\n' for w in starts).encode('ascii')
            seed_path=scratch/'seeds';seed_path.write_bytes(seed_data)
            cmd.extend([seed_path,str(a.order_seed)])
        subprocess.run(cmd,check=True)
        roots=[];hist={};paths={};visits=None
        with results.open(encoding="ascii") as f:
            for line in f:
                parts=line.split();tag=parts[0]
                if tag=="ROOT":
                    i,count,length=map(int,parts[1:4])
                    assert i==a.start+len(roots) and parts[4] in ("complete","partial")
                    roots.append([i,count,length,parts[4]])
                elif tag=="COUNT":
                    length,n=map(int,parts[1:])
                    assert length not in hist
                    hist[length]=n
                elif tag=="VISITS":
                    assert visits is None
                    visits=int(parts[1])
                else:
                    assert tag=="PATH"
                    root=int(parts[1]);w=parts[2];n=len(w)
                    assert a.record<=n<=a.target and w.startswith(starts[root]) and directed(w)==w
                    assert all(directed(w[j:j+a.k]) in patterns for j in range(n-a.k+1))
                    q=[0]
                    for move in w:q.append(q[-1]^(1<<int(move)))
                    check(q)
                    key=normal(w)
                    assert key not in paths
                    item=dict(root=root,initial_window_in_bank=patterns[directed(w[:a.k])],edges=n,path=q)
                    if seeded:item['seed_source']=seedbank[starts[root]][0]
                    if key in archives:
                        name=archives[key]
                        item.update(archive_index=name,path_to_archive=archive_map(q,donors[name]))
                    elif seeded and key in short_archive:
                        name=short_archive[key];item.update(archive_190_index=name-131,path_to_archive=archive_map(q,donors[name]))
                    paths[key]=item
    assert visits==sum(hist.values())==sum(r[1] for r in roots)
    complete=sum(r[3]=="complete" for r in roots)
    full=complete==len(starts)
    if full and not seeded and a.target==192 and a.record<=191:
        assert archives.keys()<=paths.keys()
    result=dict(dimension=9,window_edges=a.k,target=a.target,record_from=a.record,
                bank_sha256=sha256(raw).hexdigest(),pattern_order_sha256=sha256(pattern_data).hexdigest(),
                native_sha256=sha256(source.read_bytes()).hexdigest(),oriented_root_classes=len(starts),
                requested=[a.start,stop],global_node_cap=a.nodes,per_root_node_cap=a.per_root,
                complete_roots=complete,exhaustive=full,visits=visits,oriented_counts=hist,roots=roots,
                shapes_by_length=dict(Counter(len(w) for w in paths)),archived_191_recovered=sum(w in archives for w in paths),
                paths=list(paths.values()))
    suffix="" if a.donors=="records" else "-all"
    if extra_hash:result.update(extra_190_donors=len(donors)-131,extra_csv_sha256=extra_hash)
    if seeded:
        result.update(seed_edges=a.seed_edges,seed_source=str(a.seed_file) if a.seed_file else 'all directed segments of the 131 records',
                      order_seed=a.order_seed,window_classes=len(patterns),seed_order_sha256=sha256(seed_data).hexdigest(),
                      archive_190_recovered=sum(w in short_archive for w in paths),
                      unarchived_shapes_by_length=dict(Counter(len(w) for w in paths if
                          w not in archives and w not in short_archive and (len(w)!=190 or a.donors=='all'))))
        if a.seed_file:result['seed_file_sha256']=sha256(a.seed_file.read_bytes()).hexdigest()
        label=str(a.seed_edges) if a.seed_edges is not None else 'custom'
        suffix+=f'-seed{label}-{a.order_seed}'
        if a.seed_file:suffix+='-'+result['seed_file_sha256'][:10]
    out=a.output/f"stitched-{a.k}-{a.start}-{stop}-{a.target}-{a.record}-{a.nodes}-{a.per_root}{suffix}.json"
    atomic(out,result)
    for r in paths.values():
        if r["edges"]>=192:
            dest=ROUND if a.output==HERE else a.output
            atomic(dest/"longer-snake.json",dict(method="overlapping donor windows",source=out.name,**r))
    print(out.name,"roots",complete,"/",len(starts),"visits",visits,"max",max(hist),
          "shapes",result["shapes_by_length"],"archived 191 recovered",result["archived_191_recovered"],flush=True)


if __name__=="__main__":
    main()
