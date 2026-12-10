"""Use saved positive paths to construct truth assignments for their threshold formulas."""
from hashlib import sha256
import json
from pathlib import Path
import sys
from replay import HERE, read

sys.path.insert(0,str(HERE.parent))
import threshold


def audit(row,mask):
    p=row['vertices']
    selected=set(p)
    minimum=row['minimum']
    majority=row['majority']
    f,far=threshold.formula(mask,minimum,majority,row['initial_rings']+row['cycle_cuts'])
    size=len(far)
    fixed=2*size
    values=bytearray(f.count+1)
    for v,x in far.items():
        values[x]=v+256 in selected
        values[size+x]=v+256 in (p[0],p[-1])
    def truth(lit):
        return bool(values[abs(lit)])==(lit>0)
    # Every variable after the far and tip selections is a totaliser output.
    # Its forward clauses are generated after the clauses for its children.
    for clause in f.clauses:
        if clause and clause[-1]>fixed and not any(truth(x) for x in clause[:-1]):
            values[clause[-1]]=1
    assert all(any(truth(x) for x in clause) for clause in f.clauses)
    digest=sha256(f'p cnf {f.count} {len(f.clauses)}\n'.encode('ascii'))
    for clause in f.clauses:
        digest.update((' '.join(map(str,clause))+' 0\n').encode('ascii'))
    assert digest.hexdigest()==row['cnf_sha256'] and len(f.clauses)==row['clauses']
    return dict(cnf_sha256=digest.hexdigest(),variables=f.count,clauses=len(f.clauses),
                truth_assignment_sha256=sha256(values[1:]).hexdigest(),true_variables=sum(values),
                witness_edges=len(p)-1,minimum=minimum,majority=majority)


def main():
    data=read(HERE.parent/'thresholds.json')
    masks=read(HERE.parent/'native-59-5-91.json')
    output={h+'-'+k:audit(row,masks[h]) for h,s in data.items() for k,row in s.items()
            if row['status']=='witness'}
    (HERE/'threshold-assignments.json').write_text(json.dumps(output,indent=2)+'\n',encoding='utf8',newline='\n')
    print('assignments checked',len(output),'clauses',sum(r['clauses'] for r in output.values()))


if __name__=='__main__':
    main()
