"""Certify the minimum number of pieces by disjoint intervals requiring cuts."""
from collections import Counter
from itertools import combinations
import json

from joins import HERE, source


def calculate():
    donors=source('records',0,131)[2]
    reference=json.loads((HERE/'pieces-records-0-131.json').read_bytes())['donors']
    rows=[]
    counts={m:Counter() for m in ('bridge','shared')}
    for idx,path in enumerate(donors):
        transitions=[(u^v).bit_length()-1 for u,v in zip(path,path[1:])]
        minima={'bridge':192,'shared':192}
        certificates=[]
        for a,b in combinations(range(9),2):
            w=[0]
            # Keep the original coordinate numbers; b is identified with a.
            for t in transitions:
                w.append(w[-1]^(1<<(a if t==b else t)))
            # For a fixed right endpoint, the latest conflicting position
            # gives the smallest compulsory-cut interval.
            previous={}
            disjoint={m:[] for m in minima}
            for j,v in enumerate(w):
                if j>=2:
                    previous[w[j-2]]=j-2
                u=max(previous.get(v^d,-1) for d in (0,1,2,4,8,16,32,64,128,256))
                if u<0:
                    continue
                for mode,shift in [('bridge',0),('shared',1)]:
                    pairs=disjoint[mode]
                    if not pairs or u+shift>pairs[-1][1]-1:
                        assert (w[u]^w[j]).bit_count()<=1 and j-u>=2
                        pairs.append([u,j])
            for mode,pairs in disjoint.items():
                cuts=[v-1 for _,v in pairs]
                points=[0]+[k+(mode=='bridge') for k in cuts]
                ends=cuts+[len(w)-1]
                for left,right in zip(points,ends):
                    sites=w[left:right+1]
                    present=set(sites)
                    edge_count=sum(v^(1<<k) in present for v in sites for k in range(9))//2
                    assert len(sites)==len(present) and edge_count==len(sites)-1
                minima[mode]=min(minima[mode],len(pairs)+1)
            if idx in (121,122,125,126):
                certificates.append(dict(fold=[a,b],disjoint_conflicts=disjoint))
        for mode,n in minima.items():
            assert n==len(reference[idx][mode]['pieces'])
            counts[mode][n]+=1
        rows.append(dict(index=idx,minima=minima,certificates=certificates))
    result=dict(counts={m:dict(sorted(c.items())) for m,c in counts.items()},records=rows)
    (HERE/'piece-certificates.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(result['counts'])


if __name__=='__main__':
    calculate()
