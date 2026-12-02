"""Write and verify the best current missing-face witness independently of the native search."""
import json
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from search309 import HERE,masks,word
def main():
    offerings=[]
    for f in sorted(HERE.glob('batch-*.json')):
        r=json.loads(f.read_bytes())
        for x in r['chain']:
            offerings.append((x['edges'], -int(x['iteration']==-1),f,x))
    e,_,f,r=max(offerings,key=lambda x:(x[0],x[1]));q=r['vertices'];N=len(q)
    assert N==e+1 and len(set(q))==N and all(0<=x<512 for x in q)
    assert all(((q[i]^q[j]).bit_count()==1)==(j==i+1) for i,j in combinations(range(N),2))
    active=sorted(v for v in q if v<32);face=sum(1<<v for v in active);assert face in masks()
    counts=[sum((v^1<<a) in active for v in active)//2 for a in range(5)]
    positions=[]
    for j,v in enumerate(q):
        if v>=32:continue
        if j==0 or q[j-1]>=32:positions.append([])
        positions[-1].append(j)
    assert sorted(map(len,positions))==[1,1,7,7]
    report=dict(dimension=9,edges=e,vertices=q,canonical_word_hex=word(q).hex(),face_axes=[0,1,2,3,4],
       face_fixed_values=[0,0,0,0],face_mask=face,face_axis_edge_counts=counts,
       face_runs=[dict(first=s[0],last=s[-1],vertices=[q[j] for j in s]) for s in positions],
       provenance=dict(ledger=f.name,sha256=sha256(f.read_bytes()).hexdigest(),iteration=r['iteration']),
       verified_pairs=N*(N-1)//2,unit_pairs=e)
    (HERE/f'snake-{e}.json').write_text(json.dumps(report,indent=2)+'\n',encoding='ascii')
    print(e,report['verified_pairs'],f.name)
if __name__=='__main__':main()
