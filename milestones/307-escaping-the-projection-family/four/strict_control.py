"""Find eight-dimensional controls that require four omitted coordinates."""
import itertools
from pathlib import Path
from four import HERE,M,banks,key,json

def word(q):
    return [(a^b).bit_length()-1 for a,b in zip(q,q[1:])]

def longest(source,target,n):
    """For each omitted-axis count, find the longest equal visible trace."""
    answers=[(0,None) for _ in range(n+1)]
    for reversed_source in (False,True):
        x=word(source[::-1] if reversed_source else source)
        y=word(target)
        for displacement in range(1-len(x),len(y)):
            sx=max(0,-displacement);sy=sx+displacement
            limit=min(len(x)-sx,len(y)-sy)
            for i in range(limit):
                if limit-i<=answers[3][0]:break
                adj=[0]*n;back=[0]*n
                for j in range(i,limit):
                    a=x[sx+j];b=y[sy+j];adj[a]|=1<<b;back[b]|=1<<a
                    pairs=[(u,mask.bit_length()-1) for u,mask in enumerate(adj)
                           if mask and mask&(mask-1)==0 and back[mask.bit_length()-1]==1<<u]
                    pairs+=list(zip((u for u in range(n) if adj[u]==0),(v for v in range(n) if back[v]==0)))
                    for omitted in (3,4):
                        if len(pairs)<n-omitted or j-i+1<=answers[omitted][0]:continue
                        keep=pairs[:n-omitted];trace=dict(donor_offset=sx+i,donor_reversed=reversed_source,
                                target_offset=sy+i,retained_pairs=keep)
                        answers[omitted]=(j-i+1,trace)
                    if len(pairs)<n-4:break
    return dict(three=answers[3],four=answers[4])

def main():
    donors,ids,_,_,n=banks("q8")
    optimal=json.loads((M/"276-partners-of-optimal-arms/input-arms.json").read_bytes())["published"]["Carlson"]["geometric_vertices"]
    results=[dict(source=label,**longest(q,optimal,n)) for label,q in zip(ids,donors)]
    (HERE/"q8-intervals.json").write_text(json.dumps(results,separators=(",",":"))+"\n",encoding="ascii")
    print([(r["source"],r["three"][0],r["four"][0]) for r in results])
if __name__=="__main__":main()
