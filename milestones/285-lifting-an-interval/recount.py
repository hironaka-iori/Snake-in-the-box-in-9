"""Independently count longest single lifts by fixing trimmed tails before choosing an interval."""
from collections import Counter
from lifts import HERE, input_paths, save
import json

def ways(path):
    occupied=set(path)
    total=0
    for axis in range(9):
        bit=1<<axis
        side=-1
        run=0
        for v in path:
            if (v&bit)!=side:
                side=v&bit
                run=0
            x=v^bit
            if x in occupied or any(x^(1<<b) in occupied for b in range(9) if b!=axis):
                run=0
            else:
                run+=1
                total+=max(0,run-2)
    return total

if __name__=="__main__":
    data=json.loads((HERE/"lifts.json").read_bytes())
    maxima={n:max(map(int,h)) for n,h in data["histograms"].items()}
    counts=Counter()
    donors=Counter()
    for tag,p in input_paths():
        n=len(p)-1
        maximum=maxima[str(n)]
        for removed in range(n+3-maximum):
            for a in range(removed+1):
                b=n-(removed-a)
                count=ways(p[a:b+1])
                if count:
                    assert n+2-removed==maximum
                    counts[str(n)]+=count
        donors[str(n)]+=1
    for n,c in counts.items(): assert c==data["histograms"][n][str(maxima[n])]
    assert set(counts)==set(maxima)
    save(HERE/"recount.json",dict(donors=donors,maxima=maxima,attaining_moves=counts))
    print(maxima,dict(counts))
