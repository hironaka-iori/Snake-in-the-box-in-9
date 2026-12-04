"""Count donor sites fixed by each signed two-coordinate exchange."""
from itertools import combinations
from collections import Counter
from regrow import HERE,source
import json
def main():
    _,_,paths=source('records',0,131)
    hist=Counter();rows=[]
    for i,p in enumerate(paths):
        least=len(p)+1;attains=[];shared=len(p)+1;shared_at=[];sites=set(p)
        for a,b in combinations(range(9),2):
            odd=sum(((x>>a)^(x>>b))&1 for x in p)
            for phase,f in enumerate((len(p)-odd,odd)):
                hist[f]+=1
                mask=(1<<a)|(1<<b)
                common=sum(x in sites and (x if ((x>>a)^(x>>b))&1==phase else x^mask) in sites for x in p)
                if common<shared:shared=common;shared_at=[]
                if common==shared:shared_at.append([a,b,phase])
                if f<least:least=f;attains=[]
                if f==least:attains.append([a,b,phase])
        rows.append(dict(donor=i,least=least,attaining=attains,least_common=shared,attaining_common=shared_at))
    data=dict(fixed_histogram=dict(sorted(hist.items())),rows=rows,
              common_minima=[min(r["least_common"] for r in rows[:127]),min(r["least_common"] for r in rows[127:])],
              family_minima=[min(r['least'] for r in rows[:127]),min(r['least'] for r in rows[127:])])
    (HERE/'diagonals.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
    print('Family minima:',data['family_minima'],'common',data['common_minima'],'cases',sum(hist.values()))
if __name__=='__main__':main()
