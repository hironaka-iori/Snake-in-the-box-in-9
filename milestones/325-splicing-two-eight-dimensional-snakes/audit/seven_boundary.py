"""Recompute all Q7 overlap counts by Walsh transforms and verify the 90-edge boundary."""
import gzip
from itertools import combinations_with_replacement,permutations
import json
from math import factorial
import numpy as np
from prefix_audit import HERE, M, induced, read, reconstruct
from endpoint_parity import longest


def shape(path):
    def directed(p):
        mod={}
        return tuple(mod.setdefault(v^w,len(mod)) for v,w in zip(p,p[1:]))
    return min(directed(path),directed(path[::-1]))


def transform(s):
    s=s.copy()
    for width in (1,2,4,8,16,32,64):
        batch=s.reshape(-1,2,width)
        left=batch[:,0,:].copy()
        right=batch[:,1,:].copy()
        batch[:,0,:]=left+right
        batch[:,1,:]=left-right
    return s


def main():
    ledger=read(HERE.parent/'seven-results.json')
    labels=ledger['labels']
    palani=read(M/'270-optimal-seven-dimensional-arms/palani-q7.json')
    classes={}
    for name,row in palani['paths'].items():
        p=row['q7_parent']
        induced(p,7)
        assert len(p)==51
        classes.setdefault(shape(p),[]).append(name)
    assert len(classes)==6 and all(len(pair)==2 for pair in classes.values())
    assert {shape(p) for p in labels.values()}==set(classes)
    expected=list(combinations_with_replacement(sorted(labels),2))
    assert len(expected)==21
    ranks=list(permutations(range(7)))
    x=np.arange(128,dtype=np.uint16)
    permuted=np.zeros((len(ranks),128),dtype=np.uint16)
    rank_values=np.asarray(ranks,dtype=np.uint16)
    for k in range(7):
        permuted|=(((x>>k)&1)[None,:]<<rank_values[:,k,None])
    # For an indicator permuted spatially, its Fourier coefficients at
    # frequency y equal the original coefficients at inverse-permuted y.
    unmapped=np.argsort(permuted,axis=1).astype(np.uint8)
    fourier={}
    for name,p in labels.items():
        a=np.zeros(128,dtype=np.int32)
        a[p]=1
        fourier[name]=transform(a)
    cases={}
    minima={}
    low_overlap={}
    for a,b in expected:
        key=f'{a}|{b}|91'
        r=ledger['cases'][key]
        assert r['rank_end']==5040 and r['successful_frames']==0
        minimum=min(map(int,r['histogram']))
        sparse=[]
        counts=np.zeros(5040,dtype=np.int32)
        hist=np.zeros(52,dtype=np.int64)
        for start in range(0,5040,128):
            stop=min(5040,start+128)
            coeffs=fourier[a][None,:]*fourier[b][unmapped[start:stop]]
            full=transform(coeffs)
            assert np.all(full%128==0)
            overlap=full//128
            ii,jj=np.nonzero(overlap<=5)
            sparse.extend((start+int(i),int(t),int(overlap[i,t])) for i,t in zip(ii,jj))
            counts[start:stop]=((overlap>=1)&(overlap<=21)).sum(axis=1)
            hist+=np.bincount(overlap.ravel(),minlength=52)
        assert {str(i):int(v) for i,v in enumerate(hist) if v}==r['histogram']
        assert int(counts.sum())==r['candidate_frames']
        primary=np.zeros(5040,dtype=np.int32)
        for line in gzip.decompress((HERE.parent/r['alignment_counts']).read_bytes()).decode('ascii').splitlines():
            tag,i,n,positive,_=line.split()
            assert tag=='P' and int(positive)==0 and primary[int(i)]==0
            primary[int(i)]=int(n)
        assert np.array_equal(primary,counts)
        assert len(sparse)==sum(n for i,n in r['histogram'].items() if int(i)<=5)
        results=[]
        rows=[]
        for rank,translation,intersection in sparse:
            placed=[translation^int(permuted[rank,v]) for v in labels[b]]
            witness=longest(labels[a],placed,7)
            assert len(witness['common'])==intersection and witness['edges']<=90
            value=dict(rank=rank,translation=translation,edges=witness['edges'],vertices=witness['vertices'])
            if intersection==minimum:
                results.append(value)
            rows.append(dict(overlap=intersection,**value))
        assert len(results)==r['histogram'][str(minimum)]
        minima[key]=dict(minimum_overlap=minimum,placements=results)
        low_overlap[key]=rows
        cases[key]=dict(relative_placements=5040*128,complete_permutations=5040,
                        candidates=int(counts.sum()),positive_frames=0)
    positives=[r for r in ledger['cases'].values() if r.get('witness') and r['witness']['edges']==90]
    assert positives
    witnesses=[]
    for row in positives:
        result=reconstruct(labels[row['a']],labels[row['b']],7,row['witness'])
        result.update(parents=[row['a'],row['b']],permutation=row['witness']['permutation'],
                      translation=row['witness']['translation'],vertices=row['witness']['vertices'])
        perm=result['permutation']
        placed=[result['translation']^sum(1<<perm[k] for k in range(7) if v>>k&1) for v in labels[row['b']]]
        proof=longest(labels[row['a']],placed,7)
        assert proof['edges']==90
        result['independent_maximum']=proof
        witnesses.append(result)
    output=dict(directed_classes=sorted(classes.values()),cases=cases,
                complete_relative_placements=sum(r['relative_placements'] for r in cases.values()),
                candidate_frames=sum(r['candidates'] for r in cases.values()),positive_witnesses=witnesses)
    (HERE/'seven-boundary.json').write_text(json.dumps(output,indent=2)+'\n',encoding='utf8',newline='\n')
    (HERE/'seven-minimum-overlap.json').write_text(json.dumps(minima,separators=(',',':'))+'\n',encoding='utf8',newline='\n')
    (HERE/'seven-low-overlap.json.gz').write_bytes(gzip.compress(
        (json.dumps(low_overlap,separators=(',',':'))+'\n').encode(),mtime=0))
    print('placements',output['complete_relative_placements'],'frames',output['candidate_frames'],
          'attainers',[r['parents'] for r in witnesses])


if __name__=='__main__':
    main()
