"""Repair the particular far arc interrupted by a revised native return."""
from placements import HERE,read,save,checked
from starts import SOURCE


def repairs(p,forbidden):
    k=p.index(forbidden)
    def neighbours(x):return {x^1<<j for j in range(8)}
    lo=k;hi=k
    while lo>0 and p[lo-1]>=256:lo-=1
    while hi+1<len(p) and p[hi+1]>=256:hi+=1
    for left in range(max(lo,k-6),k):
        for right in range(k+1,min(hi,k+6)+1):
            a,b=p[left],p[right]
            fixed=set(p[:left+1]+p[right:])
            eligible={v for v in range(256,512) if v not in fixed and v-256 not in fixed
                      and not neighbours(v)&(fixed-{a,b})}
            stop=right-left+6
            def go(word,free):
                tip=word[-1]
                if (tip^b).bit_count()==1:
                    yield p[:left]+word+p[right:]
                    return
                if len(word)+(tip^b).bit_count()-1>stop:return
                for u in sorted(neighbours(tip)&free):
                    yield from go(word+[u],free-neighbours(tip))
            yield from go([a],eligible)


def main():
    q=read(HERE/'paths-34.json.gz')
    ranked=read(HERE/'same-tips.json.gz')
    sources={r['archive']:r for r in read(HERE/'eight-seeds.json')}
    outcomes=[]
    for row in ranked:
        if row['extendable'] or len(row['forbidden_by_interior'])!=1:continue
        parent=read(SOURCE/sources[row['source']]['source_file']);j=row['index34']
        p=parent['vertices'];start=p.index(parent['long'][0]);end=p.index(parent['long'][-1])
        l=q[j] if q[j][0]==p[start] else list(reversed(q[j]))
        assert l[0]==p[start] and l[-1]==p[end] and len(l)==end-start+1
        base=p[:start]+l+p[end+1:];f=row['forbidden_by_interior'][0]
        candidates={tuple(path) for path in repairs(base,f)}
        for path in candidates:checked(path)
        high=max(map(len,candidates),default=0)
        best=[list(p) for p in sorted(candidates) if len(p)==high]
        outcomes.append(dict(archive=row['source'],index34=j,cut=f,repaired=len(candidates),
                             best_edges=high-1 if best else None,orders=best))
    save(HERE/'detours.json.gz',outcomes)
    print([(r['archive'],r['index34'],r['repaired'],r['best_edges']) for r in outcomes])


if __name__=='__main__':main()
