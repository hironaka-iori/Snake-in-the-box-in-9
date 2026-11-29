"""Move a consecutive interval to its parallel copy and retain as much of both tails as possible."""
from collections import Counter
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(next(HERE.parent.glob("282-*"))))
from middles import BASE, check, save
sys.path.insert(0,str(BASE))
from archive import input_paths

def runs(path, bit):
    start=0
    for j in range(1,len(path)):
        if (path[j]^path[j-1])==bit:
            yield start,j-1
            start=j
    yield start,len(path)-1

def blocks(path,bit):
    index={v:i for i,v in enumerate(path)}
    obstacles=[]
    changes=[0]+[1<<i for i in range(9) if 1<<i!=bit]
    for v in path:
        mirror=v^bit
        obstacles.append(sum(1<<index[mirror^d] for d in changes if mirror^d in index))
    for s,t in runs(path,bit):
        for i in range(s,t-1):
            blocked=obstacles[i]|obstacles[i+1]
            for j in range(i+2,t+1):
                blocked |= obstacles[j]
                yield s,t,i,j,blocked

def longest_tails(n,first,last,blocked):
    """The interval [first,last] must survive; remove the nearest obstruction at each end."""
    if (blocked>>first) & ((1<<(last-first+1))-1):
        return None
    a=(blocked & ((1<<first)-1)).bit_length()
    right=blocked>>(last+1)
    b=last+(right & -right).bit_length()-1 if right else n
    return a,b

def apply_lifts(path,a,b,bit,intervals):
    out=[]
    k=a
    for i,j in intervals:
        out.extend(path[k:i+1])
        out.extend(v^bit for v in path[i:j+1])
        k=j
    out.extend(path[k:b+1])
    return out

def verify(path):
    assert len(path)==len(set(path)) and all(0<=v<512 for v in path)
    assert all(((v^w).bit_count()==1)==(j==i+1) for i,v in enumerate(path) for j,w in enumerate(path) if i<j)

def main():
    data={}
    counts={}
    examples={}
    for tag,path in input_paths():
        n=len(path)-1
        family=str(n)
        hist=counts.setdefault(family,Counter())
        best=-1
        bestcase=None
        for d in range(9):
            bit=1<<d
            for s,t,i,j,blocked in blocks(path,bit):
                a,b=longest_tails(n,i,j,blocked)
                length=b-a+2
                hist[length]+=1
                if length>best:
                    best=length
                    bestcase=(a,b,d,i,j)
        a,b,d,i,j=bestcase
        candidate=apply_lifts(path,a,b,1<<d,[(i,j)])
        verify(candidate)
        assert len(candidate)==best+1
        data[tag]=dict(maximum=best,trim=[a,n-b],axis=d,interval=[i,j])
        if family not in examples or best>len(examples[family]["path"])-1:
            examples[family]=dict(source=tag,path=candidate)
    save(HERE/"lifts.json",dict(histograms=counts,per_donor=data,witnesses=examples))
    for n,h in counts.items(): print(n,sum(h.values()),max(h),h[max(h)],flush=True)
if __name__=="__main__": main()
