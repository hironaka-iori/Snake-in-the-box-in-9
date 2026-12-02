"""Recover all 99 vertices of the 18+79+1 construction and its isometries."""
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
MILESTONES=HERE.parents[1]


def match(piece,target):
    perm={}
    for x,y,v,w in zip(piece,piece[1:],target,target[1:]):
        a=(x^y).bit_length()-1;b=(v^w).bit_length()-1
        if perm.setdefault(a,b)!=b:return None
    if len(set(perm.values()))!=len(perm):return None
    unused=iter(sorted(set(range(8))-set(perm.values())))
    axes=[perm[a] if a in perm else next(unused) for a in range(8)]
    def image(v):return sum(1<<b for a,b in enumerate(axes) if v>>a&1)
    offset=image(piece[0])^target[0]
    assert [image(v)^offset for v in piece]==target
    return dict(axes=axes,translation=offset)


def find(donor,target):
    for first in range(len(donor)-len(target)+1):
        segment=donor[first:first+len(target)]
        for reverse,p in ((False,segment),(True,segment[::-1])):
            placement=match(p,target)
            if placement:return dict(first=first,last=first+len(segment)-1,reverse=reverse,**placement)
    raise ValueError("No donor interval maps onto the specified path")


def main():
    earlier=MILESTONES/"301-arbitrary-cut-arms/cuts-q8-other97/18.json"
    q=json.loads(earlier.read_bytes())["path"]+[34]
    donors=json.loads((MILESTONES/"248-rooted-arm-capacity/parents.json").read_bytes())["rows"]
    donor=next(r["path"] for r in donors if r["donor_index"]==901)
    ref=json.loads((MILESTONES/"276-partners-of-optimal-arms/input-arms.json").read_bytes())
    carlson=ref["published"]["Carlson"]["geometric_vertices"]
    assert len(q)==len(set(q))==99 and q[-2]==42
    for i,v in enumerate(q):
        assert 0<=v<256
        for j in range(i):
            assert ((v^q[j]).bit_count()==1)==(j+1==i)
    out=dict(dimension=8,edges=98,donor_index=901,vertices=q,
             transitions=[(v^w).bit_length()-1 for v,w in zip(q,q[1:])],
             pieces=[dict(edges=j-i,donor_to_piece=find(donor,q[i:j+1])) for i,j in ((0,18),(18,97),(97,98))],
             carlson_to_constructed=find(carlson,q))
    (HERE/"q8-98-construction.json").write_text(json.dumps(out,indent=2)+"\n")
    print("98 edges, 99 distinct vertices, 4,851 vertex pairs, three donor isometries and Carlson alignment")


if __name__=="__main__":main()
