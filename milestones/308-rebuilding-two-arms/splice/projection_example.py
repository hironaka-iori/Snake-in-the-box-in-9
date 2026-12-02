"""Exhibit unrestricted two-axis redrawing beyond the two arm operations."""
from itertools import product
from splice import HERE,shape,verify,save

def vertices(word):
    p=[0]
    for a in word:p.append(p[-1]^(1<<a))
    return p

def main():
    visible=[2,3,4,5,6,7,8,2,3,4]
    def insert(axes):
        result=[]
        for j in range(11):
            if j%2==0:result.append(axes[j//2])
            if j<len(visible):result.append(visible[j])
        return result
    base=insert([0]*6);desired=insert([0,1]*3);p=vertices(base);q=vertices(desired)
    trace=[v&~3 for v in p]
    for axes in product(range(2),repeat=6):
        w=vertices(insert(axes));verify(w,9);assert [v&~3 for v in w]==trace
    variants={shape(p)}
    for a in range(9):
        for b in range(a):
            transformed=[b if s==a else a if s==b else s for s in base]
            for j in range(len(base)+1):
                variants.add(shape(vertices(base[:j]+transformed[j:])))
            positions=[k for k in range(len(base)) if base[k]!=transformed[k]]
            for i,j in enumerate(positions):
                piece=base.copy();piece[j]=transformed[j];variants.add(shape(vertices(piece)))
                for k in positions[:i]:
                    piece[k]=transformed[k];variants.add(shape(vertices(piece)));piece[k]=base[k]
    assert shape(q) not in variants
    save(HERE/"projection-example.json",dict(source_steps=base,target_steps=desired,
            source_vertices=p,target_vertices=q,common_projected_vertices=trace,
            independently_valid_assignments=64,nonmembership_checked_up_to_reversal_and_axis_permutation=True))
    print("Verified all 64 lifts and the strict example.")

if __name__=="__main__":main()
