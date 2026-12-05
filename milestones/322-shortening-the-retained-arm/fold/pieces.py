"""Partition each folded archive word into the fewest induced eight-cube paths."""
from collections import Counter
from itertools import combinations
import json
import sys

from joins import HERE, source
from folded_lift import check_path


def profile(path, a, b, n):
    w = [((v & ((1<<b)-1)) | ((v>>(b+1))<<b)) ^ (((v>>b)&1)<<a) for v in path]
    last = [-1]*(1<<(n-1))
    starts=[]
    left=0
    for j,v in enumerate(w):
        if j>=2:
            last[w[j-2]]=j-2
        left=max(left,last[v]+1)
        for k in range(n-1):
            left=max(left,last[v^(1<<k)]+1)
        starts.append(left)
    rows={}
    for shared in (0,1):
        parts=[]
        end=len(w)-1
        while True:
            first=starts[end]
            parts.append([first,end])
            if first==0:
                break
            end=first-1+shared
        parts.reverse()
        best=max((j-(starts[s-1+shared] if s else 0), j) for j,s in enumerate(starts))
        rows['shared' if shared else 'bridge']=(parts,best)
    return w, rows


def main(bank,start,stop):
    n,_,paths=source(bank,start,stop)[:3]
    results=[]
    for index,path in enumerate(paths,start):
        best={}
        for a,b in combinations(range(n),2):
            w,rows=profile(path,a,b,n)
            for mode,(parts,(length,end)) in rows.items():
                if mode not in best or (len(parts),-length)<(len(best[mode]['pieces']),-best[mode]['two_piece_max']):
                    best[mode]=dict(fold=[a,b],pieces=parts,two_piece_max=length,two_piece_interval=[end-length,end])
        for row in best.values():
            w,_=profile(path,*row['fold'],n)
            for lo,hi in row['pieces']:
                check_path(w[lo:hi+1],n-1)
        results.append(dict(donor=index,**best))
    counts={mode:dict(sorted(Counter(len(r[mode]['pieces']) for r in results).items()))
            for mode in ('shared','bridge')}
    (HERE/f'pieces-{bank}-{start}-{stop}.json').write_text(json.dumps(
        dict(bank=bank,range=[start,stop],best_fold_piece_counts=counts,donors=results),separators=(',',':'))+'\n')
    print(counts)


if __name__=='__main__':
    main(sys.argv[1],*map(int,sys.argv[2:]))
