"""Compare the native frontier with literal enumeration of all induced Q5 connectors."""
from collections import Counter
import json
from itertools import product
from three import HERE, small

def run():
    counts=Counter()
    paths=small(5,7)+small(5,8)
    neighbours=[{v^(1<<b) for b in range(5)} for v in range(32)]
    ball=[s|{i} for i,s in enumerate(neighbours)]
    def options(s,t,fixed):
        # Chordless s-to-t paths in the graph avoiding the fixed pieces and their neighbours.
        forbidden=set().union(*(ball[x] for x in fixed-{s,t}))
        def walk(prefix):
            for x in neighbours[prefix[-1]]:
                if x in prefix or (x!=t and x in forbidden):continue
                if neighbours[x].intersection(prefix[:-1]):continue
                if x==t:yield prefix[1:]
                else:yield from walk(prefix+[x])
        return list(walk([s]))
    for p in paths:
        for l in range(len(p)):
            for h in range(l+2,len(p)):
                for mask in range(1,32):
                    if mask.bit_count()<2:continue
                    mid=[x^mask for x in p[l:h+1]]
                    arm=p[:l+1]+p[h:]
                    defects={x for x in arm if any(x in ball[y] for y in mid)}
                    port=any(x in ball[mid[0]] or x in ball[mid[-1]] for x in defects)
                    if len(defects)>1:continue
                    mode='port' if port else ('inner' if defects else 'clean')
                    for d in range(1,len(p)-1):
                        if l<=d<=h or defects-{p[d]}:continue
                        fixed=set(arm+mid)-{p[d]}
                        # The deleted vertex can coincide with a retained translated vertex.
                        if p[d] in mid:fixed.add(p[d])
                        pairs=[(p[l],mid[0]),(mid[-1],p[h]),(p[d-1],p[d+1])]
                        found=[options(a,b,fixed) for a,b in pairs]
                        if all(found):counts[mode,'reachable']+=1
                        for internals in product(*found):
                            if any(any(ball[x].intersection(internals[j]) for x in a)
                                   for i,a in enumerate(internals) for j in range(i)):continue
                            counts[mode,'solutions']+=1
                            edges=len(p)+sum(map(len,internals))
                            counts[mode,'maximum']=max(counts[mode,'maximum'],edges)
    results={}
    for mode in ('port','inner','clean'):
        data=json.loads((HERE/f'five-0-46-{mode}.json').read_bytes())
        row=[counts[mode,k] for k in ('reachable','solutions','maximum')]
        assert row==[data['totals'][2],data['totals'][4],max(r['edges'] for r in data['improvements'])],(mode,row)
        results[mode]=row
    (HERE/'five-independent.json').write_text(json.dumps(results)+'\n')
    print(results)
if __name__=='__main__':run()
