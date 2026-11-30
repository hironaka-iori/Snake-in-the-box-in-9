"""Decide lifts of a prescribed projected length with designated sites fixed at their indices."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(next(HERE.parent.glob("287-*"))))
from corners import donors,project,save,verify
from interval import rebuild
G=rebuild.geometry

def options(q,axis,dim,anchors):
    fixed={q[i] for i in anchors}
    domains=[set() for _ in q]
    for left,right in zip(anchors,anchors[1:]):
        for i in range(left,right+1):
            if i in (left,right):domains[i]={q[i]};continue
            for v in range(1<<dim):
                if v&(1<<axis) or v in fixed:continue
                a=(v^q[left]).bit_count();b=(v^q[right]).bit_count()
                if a<=i-left and b<=right-i and (i-left-a)%2==0 and (right-i-b)%2==0:
                    domains[i].add(v)
    return [sorted(d) for d in domains]

def formula(q,axis,dim,anchors,target,changes):
    f=G.Formula()
    dom=options(q,axis,dim,anchors)
    x=[{v:f.variable() for v in vs} for vs in dom]
    face=[f.variable() for _ in range(len(q)+1)]
    cross=[f.variable() for _ in q]
    f.clauses.append([-face[0]])
    near=lambda v:[v^(1<<j) for j in range(dim) if j!=axis]
    for i,row in enumerate(x):
        vs=list(row.values())
        f.clauses.append(vs)
        f.clauses.extend([[-a,-b] for a,b in combinations(vs,2)])
        a,b,t=face[i],face[i+1],cross[i]
        f.clauses.extend([[a,b,-t],[-a,-b,-t],[a,-b,t],[-a,b,t]])
        if i+1<len(q):
            f.clauses.append([-t,-cross[i+1]])
            for v,u in row.items():
                f.clauses.append([-u]+[x[i+1][w] for w in near(v) if w in x[i+1]])
    by_site={}
    for j,row in enumerate(x):
        for v,y in row.items():
            for i,u in by_site.get(v,[]): f.clauses.append([-u,-y])
            for w in near(v):
                for i,u in by_site.get(w,[]):
                    if i+1==j:continue
                    pre=[-u,-y]
                    f.clauses.extend([pre+[-cross[i]],pre+[-cross[j]],pre+[face[i],face[j]],pre+[-face[i],-face[j]]])
        for v,y in row.items():by_site.setdefault(v,[]).append((j,y))
    f.at_most([-t for t in cross],len(q)-(target-(len(q)-1)))
    old=[x[i][v] for i,v in enumerate(q) if len(x[i])>1]
    if changes:f.at_most(old,len(old)-changes)
    return f,x,face,cross

def decide(folder,q,axis,dim,anchors,target,changes,scratch,tools,seconds):
    f,x,face,cross=formula(q,axis,dim,anchors,target,changes)
    cnf=scratch/"search.cnf";trace=scratch/"proof.lrat"
    trace.unlink(missing_ok=True)
    digest=f.save(cnf)
    result=dict(target=target,min_changes=changes,anchors=anchors,axis=axis,dimension=dim,projected_edges=len(q)-1,
                cnf_sha256=digest,variables=f.count,clauses=len(f.clauses),domain_sizes=[len(z) for z in x])
    try:
        proc=subprocess.run([str(G.SOLVER),"-q","--seed=1","--lrat","--no-binary",str(cnf),str(trace)],capture_output=True,timeout=seconds)
    except subprocess.TimeoutExpired:
        return dict(**result,status="open",seconds=seconds)
    if proc.returncode==20:
        assert b"s UNSATISFIABLE" in proc.stdout
        store=folder/"proofs";store.mkdir(exist_ok=True)
        packed=scratch/"original.lrat.gz";rebuild.masks.p.joins.archive(trace,packed)
        trimmed=scratch/"trim.lrat";spool=scratch/"hints.bin"
        subprocess.run([str(tools[1]),str(len(f.clauses)),str(packed),str(spool),str(trimmed)],capture_output=True,check=True,timeout=100)
        spool.unlink()
        proof=store/(digest+".lrat.gz")
        dh=rebuild.masks.p.joins.archive(trimmed,proof)
        return dict(**result,status="excluded",proof=proof.name,raw_sha256=dh,replay=rebuild.masks.p.check_proof(cnf,proof,tools[0]))
    assert proc.returncode==10 and b"s SATISFIABLE" in proc.stdout
    model={int(w) for l in proc.stdout.splitlines() if l.startswith(b"v ") for w in l.split()[1:]}
    path=[];vertices=[]
    for i,row in enumerate(x):
        v,=[v for v,literal in row.items() if literal in model];vertices.append(v)
        path.append(v|((1<<axis) if face[i] in model else 0))
        if cross[i] in model:path.append(path[-1]^(1<<axis))
    verify(path)
    assert max(path)<1<<dim and project(path,axis)==vertices and len(path)-1>=target
    assert all(vertices[i]==q[i] for i in anchors)
    altered=[i for i,v in enumerate(vertices) if v!=q[i]]
    assert len(altered)>=changes
    return dict(**result,status="witness",length=len(path)-1,changed=altered,path=path)

def fixed(n,gap,offset):
    return sorted({0,n-1,*range(offset,n,gap)})

def focus():
    return next(project(p,a) for tag,d,p,a in donors() if tag=="190-537" and a==0)

def batches(folder,jobs,seconds):
    out=folder/"decisions.json"
    data=json.loads(out.read_bytes()) if out.exists() else {}
    with TemporaryDirectory() as tmp:
        scratch=Path(tmp);tools=rebuild.masks.compilers(scratch)
        for key,q,a,d,anchors,target,changes in jobs:
            if data.get(key,{}).get("status") in ("excluded","witness"):continue
            row=decide(folder,q,a,d,anchors,target,changes,scratch,tools,seconds)
            data[key]=row;save(out,data)
            print(key,row["status"],row.get("length"),flush=True)
            if row.get("length",0)>=192 and d==9:break

if __name__=="__main__":
    q=focus()
    jobs=[(f"focus-{offset}-{target}-{change}",q,0,9,fixed(len(q),2,offset),target,change)
          for target,change in [(192,0),(191,1),(190,1),(188,1)] for offset in (0,1)]
    batches(HERE,jobs,30)
