"""Test every unedited aligned far support with both native returns of maximum length."""
from collections import Counter
from hashlib import sha256
import json
from defects import graph
from placements import HERE,M,PRIOR,read
from rank import candidates,compressed,labels


def shape(p):
    def word(q):
        d={}
        return bytes(d.setdefault(u^v,len(d)) for u,v in zip(q,q[1:]))
    return min(word(p),word(p[::-1]))


def order(adj):
    ends=sorted(v for v,k in adj.items() if len(k)==1)
    assert len(ends)==2
    p=[ends[0]]
    while p[-1]!=ends[-1]:
        p.append(next(v for v in adj[p[-1]] if len(p)==1 or v!=p[-2]))
    assert len(p)==len(adj)==len(set(p))
    assert all(((p[j]^v).bit_count()==1)==(j==i+1)
               for i,v in enumerate(p) for j in range(i+1,len(p)))
    return p


def main():
    rows=read(HERE/'far-alignments.json.gz')
    F=[int(r['far_hex'],16) for r in rows]
    longs=read(PRIOR/'maximum-59.json.gz')
    short,=read(PRIOR/'maximum-18.json.gz')
    a,b=read(PRIOR/'census.json')['fixed']
    bank={shape(r['vertex_sequence']):i for i,r in enumerate(read(M.parent/'work/bank9.json'))}
    out={}
    for plus in ([],[42],[193],[42,193]):
        group='none' if not plus else '+'.join(map(str,plus))
        fixed_a=([42] if 42 in plus else [])+a
        fixed_b=([193] if 193 in plus else [])+b
        considered=0
        found=[]
        for i,ban,tips in candidates(longs,short,fixed_a,fixed_b):
            near=set(fixed_a+fixed_b+short+longs[i])
            for j,f in enumerate(F):
                if f&ban or tips&~f: continue
                considered+=1
                union=near|{256+v for v in labels(f)}
                adj,comp=graph(union)
                if len(comp)!=1 or max(map(len,adj.values()))>2 or all(len(v)==2 for v in adj.values()):
                    continue
                p=order(adj)
                digest=sha256(','.join(map(str,p)).encode()).hexdigest()[:12]
                name=f'witness-{len(p)-1}-{digest}.json'
                record=dict(arms=plus,far_id=j,long=i,edges=len(p)-1,vertices=p,
                            distinct=len(p),pairs=len(p)*(len(p)-1)//2,archive_record=bank.get(shape(p)))
                (HERE/name).write_text(json.dumps(record,separators=(',',':'))+'\n')
                found.append(dict(filename=name,far_id=j,long=i,edges=len(p)-1,archive_record=record['archive_record']))
        out[group]=dict(mirror_compatible=considered,witnesses=found)
        print(group,considered,Counter(r['edges'] for r in found),[(r['far_id'],r['long'],r['archive_record'])
              for r in found if r['edges']>=191],flush=True)
    (HERE/'exact-unmodified.json').write_text(json.dumps(out,indent=1)+'\n')


if __name__=='__main__':main()
