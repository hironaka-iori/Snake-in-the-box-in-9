"""Substitute the native interior, with conditional reflection of the opposite set."""
from pathlib import Path
from collections import defaultdict
from hashlib import sha256
import json
import sys

HERE=Path(__file__).resolve().parent
M=HERE.parent
PREV=M/'338-moving-the-crossing-to-69'
sys.path.insert(0,str(PREV/'geometry'))
from verify import read,check_decision,catalogue,admissible_far,opposite_domain,verify_path,PREVIOUS,ADJ
from partner_masks import reflect

PAIRS={(1,122),(26,97)}


def states():
    paths=read(PREVIOUS/'paths-34.json.gz')
    fixed=read(M/'331-rebuilding-the-longer-return/census.json')['fixed']
    short,=read(M/'331-rebuilding-the-longer-return/maximum-18.json.gz')
    groups=defaultdict(list)
    for i,p in enumerate(paths):
        t=p[0],p[-1]
        if t in PAIRS:
            groups[t].append(i)
    assert set(groups)==PAIRS and all(len(ids)==10 for ids in groups.values())
    rows={}
    for row in catalogue(sorted(i for ids in groups.values() for i in ids),[42]):
        i=row['id']
        q=[[42]+fixed[0],fixed[1],short,paths[i]]
        N=set().union(*q)
        assert len(N)==99 and row['native']==N and 193 not in N
        assert sum(v.bit_count()%2==0 for v in N)==49
        for p in q:
            for k,v in enumerate(p):
                assert set(ADJ[v])&N==set(p[max(0,k-1):k]+p[k+1:k+2])
        assert row['pairs']==tuple(tuple(sorted((p[0],p[-1]))) for p in q)
        far=opposite_domain(N,row['pairs'])
        assert far==admissible_far(row)
        rows[i]=dict(index=i,native=N,pairs=row['pairs'],far=far)
    return rows,groups


def order(vertices):
    adj={v:{v^(1<<j) for j in range(9)}&vertices for v in vertices}
    ends=[v for v in vertices if len(adj[v])==1]
    assert len(ends)==2 and all(len(q) in (1,2) for q in adj.values())
    word=[min(ends)]
    while len(word)<len(vertices):
        u,=adj[word[-1]]-set(word[-2:])
        word.append(u)
    return word


def main():
    rows,groups=states()
    index={frozenset(r['native']):i for i,r in rows.items()}
    records=[]
    transfers=[]
    lower={i:0 for i in rows}
    upper={i:511 for i in rows}
    for file in [PREV/'geometry'/f'bridged-{i}.json' for i in (225,1687)]+sorted(HERE.glob('witness-*.json')):
        w=verify_path(file,rows,index)
        F=w.pop('far')
        records.append(w)
        i=w['index34']
        t=rows[i]['pairs'][3]
        lower[i]=max(lower[i],w['edges'])
        for reflected in (False,True):
            if reflected and F&{388,389}:
                continue
            G=set(map(reflect,F)) if reflected else F
            pair=tuple(sorted(map(reflect,t))) if reflected else t
            for j in groups[pair]:
                if not {v-256 for v in G}<=rows[j]['far']:
                    continue
                p=order(G|rows[j]['native'])
                if i==j and not reflected:
                    continue
                name=f"transfer-{w['edges']}-{j}-"+sha256(bytes(v-256 for v in sorted(G))).hexdigest()[:10]+'.json'
                dest=HERE/name
                dest.write_bytes((json.dumps(dict(vertices=p,edges=len(p)-1,index34=j),separators=(',',':'))+'\n').encode())
                z=verify_path(dest,rows,index,j)
                assert z.pop('far')==G and z['edges']==w['edges']
                transfers.append(dict(source=file.name,reflected=reflected,**z))
                lower[j]=max(lower[j],z['edges'])
    packed=read(HERE/'compact.json') if (HERE/'compact.json').exists() else {}
    proofs=[]
    for r in read(HERE/'results.json'):
        if r['status']=='excluded':
            proofs.append(check_decision(r,HERE,packed,rows))
            for i in r['ids']:
                upper[i]=min(upper[i],r['minimum']-1)
        elif r['status']=='witness':
            w,=[z for z in records if z['file'].endswith('/'+r['file'])]
            assert w['index34'] in r['ids'] and w['edges']>=r['minimum']
    assert all(lower[i]<=upper[i]<=191 for i in rows)
    bounds={i:[lower[i] or None,upper[i]] for i in rows}
    print(bounds)
    print('orders',len(records),len(transfers),'proofs',len(proofs))
    (HERE/'coverage.json').write_bytes((json.dumps(dict(bounds=bounds,originals=records,transfers=transfers,proofs=proofs),indent=1)+'\n').encode())


if __name__=='__main__':
    main()
