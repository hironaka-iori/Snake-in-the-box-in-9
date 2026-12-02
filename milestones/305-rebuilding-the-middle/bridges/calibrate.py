"""Find the exact unrestricted central gaps of known 191s relative to novel 190 donors."""
from bisect import bisect_left
from collections import Counter
import csv
from hashlib import sha256
import io
import json
from pathlib import Path
from zipfile import ZipFile
from bridge_inputs import HERE,MILESTONES,name,save,steps,old


def load_190():
    with ZipFile(MILESTONES.parent/"work/record_snakes.csv.zip") as z:
        raw=z.read("snakes_dim9_190.csv")
    donors=[list(map(int,r["vertices"].split())) for r in csv.DictReader(io.StringIO(raw.decode()))]
    return donors,sha256(raw).hexdigest()


def prefix_length(a,b):
    return next((i for i,(x,y) in enumerate(zip(a,b)) if x!=y),min(len(a),len(b)))


def terminal_index(q):
    w=steps(q)
    rows=sorted((name(s[i:]),i if sign==1 else len(w)-i,sign)
                for s,sign in ((w,1),(w[::-1],-1)) for i in range(len(s)))
    return [r[0] for r in rows],rows


def terminal(query,index,source):
    keys,rows=index;i=bisect_left(keys,query)
    candidates=rows[max(0,i-1):i+1]
    n,vertex,direction=max((prefix_length(query,w),vertex,direction) for w,vertex,direction in candidates)
    return [n,source,vertex,direction]


def placement(q,target,entry,length=None):
    maximum,donor,first,sign=entry
    n=maximum if length is None else length
    assert 0<n<=maximum
    piece=[q[first+sign*j] for j in range(n+1)]
    m={};used=set()
    for a,b in zip(steps(piece),steps(target[:n+1])):
        if a in m: assert m[a]==b
        else: assert b not in used;m[a]=b;used.add(b)
    rest=iter(sorted(set(range(9))-used))
    perm=[m[i] if i in m else next(rest) for i in range(9)]
    def image(v):return sum(1<<y for x,y in enumerate(perm) if v>>x&1)
    shift=target[0]^image(piece[0])
    assert [image(v)^shift for v in piece]==target[:n+1]
    return dict(donor=donor,start_vertex_index=first,index_step=sign,edges=n,axes=perm,translation=shift)


def main():
    target_file=MILESTONES.parent/"work/bank9.json"
    targets=[r["vertex_sequence"] for r in old.read(target_file)]
    donors,fingerprint=load_190()
    queries=[(name(steps(q)),name(steps(q)[::-1])) for q in targets]
    old14={name(w[i:i+14]) for pair in queries for w in pair for i in range(len(w)-13)}
    assert len(old14)==808
    pairs=[[] for q in targets];eligible=[]
    for donor,q in enumerate(donors):
        w=steps(q)
        if not any(name(w[i:i+14]) not in old14 for i in range(len(w)-13)):continue
        eligible.append(donor);idx=terminal_index(q)
        for out,(p,s) in zip(pairs,queries):out.append((terminal(p,idx,donor),terminal(s,idx,donor)))
    assert len(eligible)==691
    combined=Counter();same=Counter();singles=Counter();data=[];controls={}
    for i,(q,by_donor) in enumerate(zip(targets,pairs)):
        p=max((a for a,b in by_donor),key=lambda a:a[0])
        s=max((b for a,b in by_donor),key=lambda b:b[0])
        gap=max(0,191-p[0]-s[0]);combined[gap]+=1
        ap,az=max(by_donor,key=lambda pair:pair[0][0]+pair[1][0])
        one_gap=max(0,191-ap[0]-az[0]);same[one_gap]+=1
        row=dict(target=i,longest_initial=placement(donors[p[1]],q,p),
                 longest_final=placement(donors[s[1]],q[::-1],s),minimum_gap=gap,
                 best_single_donor=dict(minimum_gap=one_gap,initial=placement(donors[ap[1]],q,ap),
                                        final=placement(donors[az[1]],q[::-1],az)),
                 individual_terminal_lengths=[[a[0],b[0]] for a,b in by_donor])
        data.append(row)
        for a,b in by_donor:
            individual=max(0,191-a[0]-b[0]);singles[individual]+=1
            if 1<=individual<=12 and individual not in controls:
                controls[individual]=dict(target=i,donor=a[1],width=individual,cut=min(a[0],b[0]),vertices=q,
                      bridge=q[a[0]:192-b[0]],initial=placement(donors[a[1]],q,a),
                      final=placement(donors[b[1]],q[::-1],b))
    case=dict(target_length=191,donor_length=190,eligible=eligible,
              target_sha256=sha256(target_file.read_bytes()).hexdigest(),csv_sha256=fingerprint,
              best_pair_by_target=dict(combined),best_single_by_target=dict(same),
              individual_pairs_by_gap=dict(singles),targets=data)
    save(HERE/"shorter-donor-ends.json",case);save(HERE/"positive-controls.json",controls)
    print("different donors",dict(combined),"one donor",dict(same),"control widths",sorted(controls),flush=True)


if __name__=="__main__":main()
