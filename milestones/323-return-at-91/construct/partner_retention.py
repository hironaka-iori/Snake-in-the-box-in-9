"""Necessary simultaneous retention bounds for the five donors paired to donor 59."""
from collections import Counter
import json
from construct import DONORS,HERE,NEIGHBOURS,charts,partners

NEAR=[{x^(1<<k) for k in range(9)} for x in range(512)]
EVEN={x for x in range(512) if x.bit_count()%2==0}


def possible(row,arm,minimum):
    native=set(row['run']+row['other'])
    ports=set(row['ports'])
    if set(arm)&(native-ports):
        return 'forbidden mirror'
    fixed=native|{v+256 for v in ports|set(arm)}
    tips=set(row['native_tips'])
    degree={v:len(NEAR[v]&fixed) for v in fixed}
    if any(d>2 for d in degree.values()) or any(degree[v]>1 for v in tips):
        return 'forced degree'
    # With maximum degree two a fixed component is a cycle iff none of its
    # vertices has degree at most one. Such a cycle remains in every superset.
    unseen=set(fixed)
    while unseen:
        v=next(iter(unseen)); component={v}; todo=[v]
        for x in todo:
            new=(NEAR[x]&fixed)-component
            component|=new; todo.extend(new)
        if all(degree[x]==2 for x in component):
            return 'forced cycle'
        unseen-=component
    available={256+x for x in range(256) if x not in native-ports}-fixed
    for x in fixed:
        if degree[x]==2 or x in tips:
            available-=NEAR[x]
    allowed=fixed|available
    v=next(iter(fixed)); reach={v}; todo=[v]
    for x in todo:
        new=(NEAR[x]&allowed)-reach
        reach|=new; todo.extend(new)
    if fixed-reach:
        return 'disconnected'
    n=len(reach&EVEN); m=len(reach)-n
    if 2*min(n,m)+int(n!=m)<minimum:
        return 'colour capacity'
    return 'open'


def upper(row,arm,minimum):
    def windows(length):
        return [possible(row,arm[i:i+length+1],minimum) for i in range(len(arm)-length)]
    lo,hi=-1,len(arm)
    while hi-lo>1:
        mid=(lo+hi)//2
        if 'open' in windows(mid): lo=mid
        else: hi=mid
    # The first completely rejected length bounds all longer lengths by containment.
    reasons=Counter(windows(hi)); assert reasons['open']==0 and (hi==len(arm) or sum(reasons.values())==len(arm)-hi)
    return dict(upper_edges=lo,first_excluded=hi,exclusions=reasons)


def main():
    core=DONORS[59][5:]; pairs=partners(59); rows=[]
    for c in charts(core,False):
        rec={k:v for k,v in c.items() if k!='run'}
        rec['partners']=[dict(index=i,any=upper(c,arm,1),at_least_192=upper(c,arm,193)) for i,arm in enumerate(pairs)]
        rows.append(rec)
    dest=HERE/'partner-retention.json'
    dest.write_text(json.dumps(dict(donor=59,offset=5,retained=91,partners=pairs,rows=rows),separators=(',',':'))+'\n')
    print([(r['ports'],max(c['any']['upper_edges'] for c in r['partners']),
           max(c['at_least_192']['upper_edges'] for c in r['partners'])) for r in rows],flush=True)


if __name__=='__main__':
    main()
