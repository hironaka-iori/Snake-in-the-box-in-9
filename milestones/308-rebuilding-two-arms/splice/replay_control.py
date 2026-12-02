"""Rebuild the 98-edge witness directly from its two 96-edge donors."""
import json
import sys
from splice import HERE,bank,directed,steps,save,verify

def main():
    blocks="--blocks" in sys.argv
    stored=json.loads((HERE/("control-blocks.json" if blocks else "control.json")).read_bytes())
    dim,_,donors,_=bank("outside8");q=stored["vertices"]
    if blocks:donors={k:p for k,p in donors.items() if k in stored["selected_catalogue"]}
    verify(q,dim)
    left,right=stored["selected_witness" if blocks else "best"];cut=left["free"]+left["length"]
    combined=[]
    for source,arm in ((left,q[left["free"]:cut+1][::-1]),(right,q[cut:cut+right["length"]+1])):
        named=directed(steps(arm));width=len(arm)-1
        congruent=[];ordinary=set()
        for label,p in donors.items():
            w=steps(p)
            for i in range(len(w)+1-width):
                block=w[i:i+width]
                ordinary.update((directed(block),directed(block[::-1])))
                if named in (directed(block),directed(block[::-1])):congruent.append([label,i])
        assert (not congruent)==(source["change"]!="none")
        native=steps(donors[source["donor"]][source["offset"]:source["offset"]+width+1])
        if source["reversed"]:native.reverse()
        a,b=source["axes"];k=source["position"]
        desired=steps(arm);uncorrected=desired.copy()
        if source["change"]=="none":indices=[]
        elif source["change"]=="substitution":indices=[k]
        elif source["change"]=="suffix interchange":indices=list(range(k,width))
        else:indices=[k,source["second_position"]]
        def interchange(word,positions):
            for j in positions:word[j]=b if word[j]==a else a if word[j]==b else word[j]
        interchange(uncorrected,indices)
        if source["change"]=="interior translation":
            weak={named}
            for i,x in enumerate(desired):
                for y in range(dim):weak.add(directed(desired[:i]+[y]+desired[i+1:]))
            for x in range(dim):
                for y in range(x):
                    swapped=[y if z==x else x if z==y else z for z in desired]
                    for i in range(width+1):weak.add(directed(desired[:i]+swapped[i:]))
            assert not weak.intersection(ordinary)
        perm=dict(zip(native,uncorrected));missing=iter(sorted(set(range(dim))-set(perm.values())))
        axes=[perm[a] if a in perm else next(missing) for a in range(dim)]
        actual=[axes[a] for a in native]
        assert actual==uncorrected
        interchange(actual,indices)
        rebuilt=[arm[0]]
        for axis in actual:rebuilt.append(rebuilt[-1]^(1<<axis))
        assert rebuilt==arm
        cert=dict(donor=source["donor"],source_offset=source["offset"],source_reversed=source["reversed"],
             relabelling=axes,placed_root=arm[0],arm_vertices=rebuilt,literal_matches=congruent)
        if source["change"]=="substitution":cert["substitution"]=dict(edge=k+1,old=uncorrected[k],new=actual[k])
        else:cert["change"]=dict(kind=source["change"],one_based_positions=[j+1 for j in indices],axes=[a,b])
        combined.append(cert)
    result=q[:left["free"]]+combined[0]["arm_vertices"][::-1]+combined[1]["arm_vertices"][1:]+q[len(q)-right["free"]:]
    assert result==q;verify(result,dim)
    save(HERE/("q8-block-construction.json" if blocks else "q8-construction.json"),dict(dimension=dim,target=98,arms=combined,
         free_tips=[left["free"],right["free"]],final_transition=steps(q)[-1],vertices=result,donor_indices=list(donors)))
    print("Verified both necessary arm changes and all 99 vertices.")

if __name__=="__main__":main()
