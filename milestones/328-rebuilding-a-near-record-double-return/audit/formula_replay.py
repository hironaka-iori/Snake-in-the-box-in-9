"""Independently encode the ten native-mask formulas and exhibit the 190-edge boundary."""
from hashlib import sha256
from itertools import combinations
from math import comb
import gzip
import json
from geometry import HERE, RUNS, PARENT, native
from formulas import Formula, bounds, caps

NEAR=[tuple(v^1<<k for k in range(9)) for v in range(512)]


def faces(d):
    for axes in combinations(range(9),d):
        mask=sum(1<<k for k in axes)
        offsets=sorted(sum(1<<k for k in s) for i in range(d+1) for s in combinations(axes,i))
        for start in range(512):
            if not start&mask:
                yield [start+v for v in offsets]


def encode(fixed,forbidden,minimum,colour):
    n={v:set(NEAR[v])&fixed for v in range(512)}
    full={v for v in fixed if len(n[v])==2}
    parts=[]
    remain=fixed.copy()
    while remain:
        todo={remain.pop()}
        done=set(todo)
        while todo:
            w=todo.pop()
            new=(n[w]&remain)-done
            remain-=new
            done|=new
            todo|=new
        parts.append(done)
    options=[v for v in range(512) if v not in fixed and v not in forbidden and len(n[v])<=2
             and not n[v]&full and all(len(c&n[v])<=1 for c in parts)]
    f=Formula()
    use={v:f.variable() for v in options}
    tip={v:f.variable() for v in sorted(fixed|set(options)) if len(n[v])<2}
    f.exactly(list(tip.values()),2)
    for v in sorted(fixed|set(options)):
        if v in full:
            continue
        neighbours=[use[w] for w in NEAR[v] if w in use]
        guard=[] if v in fixed else [-use[v]]
        deg=len(n[v])
        bounds(f,neighbours,1-deg,2-deg,guard)
        if v in tip:
            e=tip[v]
            if v in use:
                f.clauses.append([-e,use[v]])
            bounds(f,neighbours,0,1-deg,[-e])
            bounds(f,neighbours,2-deg,len(neighbours),guard+[e])
    for side in (0,1):
        need=(minimum+1)//2+int(minimum%2==0 and side==colour)
        need-=sum(v.bit_count()%2==side for v in fixed)
        neg=[-x for v,x in use.items() if v.bit_count()%2==side]
        f.at_most(neg,len(neg)-need)
    for d in (2,3,4):
        for face in faces(d):
            available=[use[v] for v in face if v in use]
            if d==4:
                mask=sum(1<<i for i,v in enumerate(face) if v in use or v in fixed)
                limit=caps()[mask]
            else:
                limit=3 if d==2 else 5
            limit-=sum(v in fixed for v in face)
            if limit>=len(available):
                continue
            assert limit>=0
            if d==4 and comb(len(available),limit+1)>64:
                f.at_most(available,limit)
            else:
                f.clauses.extend([-z for z in c] for c in combinations(available,limit+1))
    return f,use,tip


def digest(f):
    h=sha256(f'p cnf {f.count} {len(f.clauses)}\n'.encode('ascii'))
    for c in f.clauses:
        h.update((' '.join(map(str,c))+' 0\n').encode('ascii'))
    return h.hexdigest()


def all_masks():
    out={}
    full=set().union(*RUNS)
    for name in ['intact',180,129,36,42]:
        retained=[q if name=='intact' else [v for v in q if v!=name] for q in RUNS]
        fixed=set().union(*retained)
        middle=set().union(*(q[1:-1] for q in retained))
        extra=[v for v in range(256) if v not in fixed and not set(NEAR[v])&middle]
        for size in range(len(extra)+1):
            for add in combinations(extra,size):
                occupied=fixed|set(add)
                parts=native.components(occupied)
                assert len(parts)>=3 and set(parts[0])==set(RUNS[1])
                ports={v+256 for r in parts[1:] for v in (r[0],r[-1])}
                key=','.join(map(str,sorted(occupied^full))) or 'intact'
                item=out.setdefault(key,dict(occupied=occupied,ports=ports,cases=[]))
                assert item['occupied']==occupied and item['ports']==ports
                item['cases'].append(name)
    return out


def assignment(f,use,tips):
    occ=set(PARENT)
    values=bytearray(f.count+1)
    for v,x in use.items():
        values[x]=v in occ
    for v,x in tips.items():
        values[x]=v in (PARENT[0],PARENT[-1])
    cutoff=len(use)+len(tips)
    def holds(x):
        return bool(values[abs(x)])==(x>0)
    for clause in f.clauses:
        if clause[-1]>cutoff and not any(holds(x) for x in clause[:-1]):
            values[clause[-1]]=1
    assert all(any(holds(x) for x in clause) for clause in f.clauses)
    return sha256(values[1:]).hexdigest()


def main():
    archive=native.read(HERE.parent/'decisions-32810.json')
    expected=all_masks()
    assert len(archive)==len(expected)==10 and {r['native_key'] for r in archive}==set(expected)
    receipts=[]
    for row in archive:
        k=row['native_key']
        occ=expected[k]['occupied']
        ports=expected[k]['ports']
        fixed=occ|ports
        banned=set(range(256))-occ
        assert set(row['required'])==fixed and set(row['banned'])==banned
        assert (row['minimum'],row['colour'],row['pins'],row['cycle_cuts'],row['status'])==(191,0,[],[],'excluded')
        f,use,tip=encode(fixed,banned,191,0)
        h=digest(f)
        assert h==row['cnf_sha256'],(k,h,row['cnf_sha256'])
        raw=sha256()
        with gzip.open(HERE.parent/'proofs'/row['proof'],'rb') as file:
            while block:=file.read(65536):
                raw.update(block)
        assert raw.hexdigest()==row['raw_sha256'] and row['replay'].startswith(
            f'VERIFIED UNSAT variables={f.count} input_clauses={len(f.clauses)} ')
        receipts.append(dict(native_key=k,containment=expected[k]['cases'],required_ports=sorted(ports),
                             variables=f.count,clauses=len(f.clauses),cnf_sha256=h,proof_sha256=raw.hexdigest()))
    # Exactly 190 edges have 96 vertices of the endpoint colour and 95 of the other.
    occ=expected['intact']['occupied']
    colour=PARENT[0].bit_count()%2
    f,use,tips=encode(occ|expected['intact']['ports'],set(range(256))-occ,190,colour)
    assert set(PARENT)>=(occ|expected['intact']['ports'])
    witness=dict(edges=190,majority=colour,variables=f.count,clauses=len(f.clauses),
                 cnf_sha256=digest(f),assignment_sha256=assignment(f,use,tips))
    (HERE/'formula-replay.json').write_text(json.dumps(dict(proofs=receipts,boundary=witness),indent=2)+'\n',
                                            encoding='utf8',newline='\n')
    print('reproduced',len(receipts),'complete formulas; 190-edge assignment satisfies',len(f.clauses),'clauses')


if __name__=='__main__':
    main()
