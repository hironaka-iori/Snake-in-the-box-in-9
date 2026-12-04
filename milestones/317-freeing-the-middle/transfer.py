"""Transfer exact exclusions under ordered cube isometry, reversal and interval inclusion."""
from pathlib import Path
from collections import defaultdict,Counter
import sys,json
from bridges import HERE,records,catalogue

def columns(q):
    return [sum(1<<i for i,v in enumerate(q) if (v^q[0]) & (1<<b)) for b in range(9)]

def signature(cols,n,chart):
    (l,r),(a,b)=chart
    marker=(l+1,a-r+1,n-b)
    first=(1<<(l+1))-1; mid=(1<<(a-r+1))-1
    code=tuple(sorted((c&first) | (((c>>r)&mid)<<(l+1)) | ((c>>b)<<(l+a-r+2)) for c in cols))
    return (marker,code)

def sig(source,chart,col,n):
    forward=signature(col[source][0],n,chart)
    (l,r),(a,b)=chart
    rev=((n-1-b,n-1-a),(n-1-r,n-1-l))
    return min(forward,signature(col[source][1],n,rev))

def wider(w,z):
    (l,r),(a,b)=w;(ll,rr),(aa,bb)=z
    return l<=ll and rr<=r and a<=aa and bb<=b

def main():
    _, targets,_=catalogue('near190')
    cols=[(columns(q),columns(q[::-1])) for q in targets]
    receipt=next(HERE.glob('native-even-0-26764-*.tsv'))
    verdicts={int(r[1]):r[4] for r in map(str.split,receipt.read_text().splitlines())}
    groups=defaultdict(list); allrows=defaultdict(list)
    for i,row in enumerate(records('new-even')):
        s,_,_,v=row['target_ports']; chart=tuple(sorted(((s,v),tuple(row['target_gap']))))
        rid=row['record']; key=sig(rid,chart,cols,len(targets[rid]))
        groups[key].append((i,rid,chart));allrows[rid].append((i,chart,key))
    directly={i for i,v in verdicts.items() if v=='excluded'}
    proofkeys={key for key,rows in groups.items() if any(i in directly for i,r,c in rows)}
    symmetry_count=sum(len(rows) for key,rows in groups.items() if key in proofkeys)
    receipts=[];generations=[]
    while True:
        new=set()
        for rid,items in allrows.items():
            known=[(i,c) for i,c,key in items if key in proofkeys]
            for i,c,key in items:
                if key in proofkeys or key in new:continue
                parent=next((j for j,w in known if wider(w,c)),None)
                if parent is not None:
                    receipts.append([i,parent]);new.add(key)
        if not new:break
        proofkeys.update(new);generations.append(len(new))
    count=sum(len(rows) for key,rows in groups.items() if key in proofkeys)
    allclosed={i for key in proofkeys for i,_,_ in groups[key]}
    decision=dict(donors=sum(map(len,groups.values())),placements=len(verdicts),isometry_classes=len(groups),
        direct=len(directly),closed_after_symmetry=symmetry_count,additional_classes_by_iteration=generations,
        certified_donors=count,certified_placements=len(allclosed&verdicts.keys()),closed_classes=len(proofkeys),
        inclusion_certificates=receipts)
    (HERE/'transferred.json').write_text(json.dumps(decision,separators=(',',':'))+'\n')
    print({k:v for k,v in decision.items() if k!='inclusion_certificates'})

if __name__=='__main__':main()
