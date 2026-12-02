"""Build all half-occupied induced linear forests by exact splitting into two saturated facets."""
from collections import Counter
from math import comb
from pathlib import Path
import json
import sys

HERE=Path(__file__).resolve().parent


class Cube:
    def __init__(self,n):
        self.n=n
        self.vertices=1<<n
        self.full=(1<<self.vertices)-1
        self.low=[sum(1<<v for v in range(self.vertices) if not(v>>j&1)) for j in range(n)]
        self.moves=[(self.low[0],1)]
        for j in range(n-1):
            swap_from=self.full ^ self.low[j]
            self.moves.append((swap_from & self.low[j+1],1<<j))

    def neighbour(self,mask,j):
        lower=self.low[j]; dist=1<<j
        return ((mask & lower)<<dist)|((mask>>dist)&lower)

    def degree_two(self,mask):
        one=two=0
        for axis in range(self.n):
            neighbours=self.neighbour(mask,axis)
            two |= one & neighbours
            one |= neighbours
        return two & mask

    def forest(self,mask):
        while mask:
            new=self.degree_two(mask)
            if new==mask: return False
            mask=new
        return True

    def orbit(self,mask):
        seen={mask}; queue=[mask]
        while queue:
            current=queue.pop()
            for low,delta in self.moves:
                changes=(current ^ (current>>delta)) & low
                other=current ^ changes ^ (changes<<delta)
                if other not in seen:
                    seen.add(other); queue.append(other)
        return seen

    def edge_counts(self,mask):
        return [(mask & self.low[j] & self.neighbour(mask,j)).bit_count() for j in range(self.n)]


def main():
    seed=json.loads((HERE/'direct_faces.json').read_bytes())
    previous=Cube(5)
    records={x['mask']:previous.orbit(x['mask']) for x in seed['orbits_of_16']}
    report={}
    for n in range(6,int(sys.argv[1])+1):
        cube=Cube(n)
        labelled={x for group in records.values() for x in group}
        tight={x:previous.degree_two(x) for x in labelled}
        seen=set(); next_records={}; expected=0; good_pairs=0
        for first,images in records.items():
            for second in labelled:
                shared=first&second
                if shared & (tight[first]|tight[second]): continue
                joined=first | (second<<previous.vertices)
                if shared.bit_count()>1 and not cube.forest(joined): continue
                good_pairs+=1
                expected+=len(images)
                if joined not in seen:
                    group=cube.orbit(joined)
                    if not group.isdisjoint(seen): raise ValueError('overlapping orbits')
                    seen.update(group)
                    next_records[min(group)]=group
        if expected!=len(seen): raise ValueError((expected,len(seen)))
        rows=[dict(mask=str(key),orbit=len(group),edges_per_axis=cube.edge_counts(key)) for key,group in next_records.items()]
        by_essential=Counter()
        for x in rows: by_essential[sum(v>0 for v in x['edges_per_axis'])]+=x['orbit']
        report[n]=dict(first_orbits=len(records),second_masks=len(labelled),candidate_pairs=len(records)*len(labelled),
                       accepted_pairs=good_pairs,labelled=expected,orbits=rows,by_active_axes=dict(sorted(by_essential.items())))
        print(n,expected,len(rows),dict(sorted(by_essential.items())),flush=True)
        records=next_records; previous=cube
        (HERE/'saturated.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8',newline='\n')


if __name__=='__main__':
    main()
