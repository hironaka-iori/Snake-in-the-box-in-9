"""Exhaust the subsets of each small undominated set and check all attaining paths."""
from functools import cache
from itertools import combinations
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent


@cache
def bound(core, through=False, colour=None):
    holes=tuple(x for x in range(256) if all((x^v).bit_count()>=2 for v in core))
    neighbours=[sum(1<<j for j,x in enumerate(holes) if (x^v).bit_count()==1) for v in holes]
    best=0
    for mask in range(1<<len(holes)):
        available=mask
        terminal=internal=0
        while available:
            connected=available & -available
            fringe=connected
            while fringe:
                bit=fringe & -fringe
                fresh=neighbours[bit.bit_length()-1] & mask & ~connected
                connected|=fresh
                fringe=(fringe^bit)|fresh
            available^=connected
            if connected.bit_count()==1:
                if colour is not None and holes[connected.bit_length()-1].bit_count()%2!=colour:
                    break
                terminal+=1
            elif connected.bit_count()==3:
                internal+=1
            else:
                break
        else:
            if terminal<=2:
                best=max(best,internal if through else terminal+2*internal)
    return best if through else best+2


def main(through=False,colour=None):
    donors=json.loads((HERE.parents[1]/'248-rooted-arm-capacity/parents.json').read_bytes())['rows']
    suffix='' if colour is None else '-colour'+str(colour)
    data=json.loads((HERE/(('returns' if through else 'crossings')+suffix+'.json')).read_bytes())
    result={}
    for ref,ks in data.items():
        original,=[r['path'] for r in donors if r['donor_index']==int(ref)]
        result[ref]={}
        for ks_,row in ks.items():
            k=int(ks_)
            ell=row['length']
            start=row['offset']
            window=original[start:start+ell+1]
            longer=[bound(tuple(original[i:i+m+1]),through,colour) for m in range(ell+1,len(original))
                    for i in range(len(original)-m)]
            assert all(x<k for x in longer)
            p=row['witness']
            assert all(0<=v<512 for v in p) and len(set(p))==len(p)
            assert colour is None or p[0].bit_count()%2==p[-1].bit_count()%2==colour
            assert any(p[i:i+len(window)] in (window,window[::-1]) for i in range(len(p)-ell))
            for j,y in enumerate(p):
                for i in range(j):
                    assert ((p[i]^y).bit_count()==1) == (i+1==j)
            crossings=sum((v^w)==256 for v,w in zip(p,p[1:]))
            native_runs=[]
            i=0
            while i<len(p):
                j=i+1
                while j<len(p) and p[i]//256==p[j]//256:
                    j+=1
                if p[i]<256 and i>0 and j<len(p) and not set(window).intersection(p[i:j]):
                    native_runs.append(p[i:j])
                i=j
            assert (len(native_runs) if through else crossings)>=k
            result[ref][ks_]=dict(longest=ell,excluded_windows=len(longer),largest_bound_above=max(longer,default=None),
                                   witness_edges=len(p)-1,witness_crossings=crossings,through_runs=len(native_runs))
    (HERE/(('return-audit' if through else 'crossing-audit')+suffix+'.json')).write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(sum(map(len,result.values())),'sharp cases and',bound.cache_info().currsize,'distinct labelled longer intervals')

if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser()
    ap.add_argument('--through',action='store_true')
    ap.add_argument('--colour',type=int,choices=[0,1])
    args=ap.parse_args()
    main(args.through,args.colour)
