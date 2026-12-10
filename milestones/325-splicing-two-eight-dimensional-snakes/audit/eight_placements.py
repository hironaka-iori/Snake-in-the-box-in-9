"""Independently reproduce every Carlson-pair permutation's candidate counts."""
from collections import Counter
import gzip
from itertools import islice,permutations
import json
from math import factorial
import numpy as np
from prefix_audit import HERE, read


def walsh(a):
    a=a.copy()
    for width in (1,2,4,8,16,32,64,128):
        group=a.reshape(-1,2,width)
        left=group[:,0].copy()
        right=group[:,1].copy()
        group[:,0]=left+right
        group[:,1]=left-right
    return a


def main():
    self=read(HERE.parent/'self-results.json')
    rare=read(HERE.parent/'rare-results.json')
    p=self['labels']['donor-20']
    base=np.zeros(256,dtype=np.int32)
    base[p]=1
    fourier=walsh(base)
    targets={}
    for source in [self,rare]:
        for key,row in source['cases'].items():
            if row['rank_end']!=40320:
                continue
            limit=8 if source is rare else 2*(197-row['target'])+1
            counts=np.zeros(40320,dtype=np.int32)
            full_sites=[] if limit<=19 else None
            targets[key]=(row,limit,counts,full_sites)
    ranks=permutations(range(8))
    sites=np.arange(256,dtype=np.uint16)
    histogram=np.zeros(100,dtype=np.int64)
    for start in range(0,40320,128):
        batch=np.array(list(islice(ranks,128)),dtype=np.uint16)
        size=len(batch)
        end=start+size
        mapped=np.zeros((size,256),dtype=np.uint16)
        for b in range(8):
            mapped|=((sites>>b)&1)[None,:]<<batch[:,b,None]
        inverse=np.argsort(mapped,axis=1)
        sums=walsh(fourier[None,:]*fourier[inverse])
        assert np.all(sums%256==0)
        overlaps=sums//256
        histogram+=np.bincount(overlaps.ravel(),minlength=100)
        for row,limit,counts,full_sites in targets.values():
            ok=(overlaps>=1)&(overlaps<=limit)
            counts[start:end]=ok.sum(axis=1)
            if full_sites is not None:
                y,z=np.nonzero(ok)
                full_sites.extend((int(v)+start,int(t),int(overlaps[v,t])) for v,t in zip(y,z))
    summary={}
    for key,(row,t,counts,full_sites) in targets.items():
        assert {str(i):int(k) for i,k in enumerate(histogram) if k}==row['histogram']
        assert int(counts.sum())==row['candidate_frames']
        lines=gzip.decompress((HERE.parent/row['alignment_counts']).read_bytes()).decode('ascii').splitlines()
        if full_sites is not None:
            assert [tuple(map(int,line.split()[1:4])) for line in lines]==full_sites
        else:
            native=np.zeros(40320,dtype=np.int32)
            for line in lines:
                tag,rank,number,positive,states=line.split()
                assert tag=='P'
                native[int(rank)]=int(number)
            assert np.array_equal(native,counts)
        summary[key]=dict(target=row['target'],overlap_limit=t,relative_isometries=40320*256,
                          candidate_sites=int(counts.sum()),directly_matched_sites=len(full_sites or []),
                          directly_matched_rank_counts=len(counts))
    (HERE/'eight-placement-evidence.json').write_text(json.dumps(summary,indent=2)+'\n',encoding='utf8',newline='\n')
    print([(k,v['candidate_sites']) for k,v in summary.items()])


if __name__=='__main__':
    main()
