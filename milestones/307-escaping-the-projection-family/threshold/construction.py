"""Extract an explicit pair of extremisers and a short transition-level description."""
import runpy
from pathlib import Path
d=runpy.run_path(str(Path(__file__).with_name("verify.py")))
HERE,read,save,valid,canonical=[d[k] for k in ("HERE","read","save","valid","canonical")]

def transitions(q):
    return [(u^v).bit_length()-1 for u,v in zip(q,q[1:])]

def main():
    folder=HERE/"167"
    r=read(folder/"closure.json");first=read(folder/"first-exit.json")
    source=first["source_vertices"];out=[]
    for where in r["new189"]:
        candidate=read(folder/where["file"])["added"][where["row"]]
        assert candidate["source"]==3186 and candidate["mask"]==41 and candidate["offset"]==0 and candidate["free"]==[0,22]
        q=candidate["vertices"];valid(q);out.append(q)
    q,z=out
    assert q[:179]==z[:179] and q[179]!=z[179] and canonical(q)!=canonical(z)
    perm=[5,1,2,0,4,3,6,7,8]
    shift=9
    image=[sum(((u>>a)&1)<<b for a,b in enumerate(perm))^shift for u in source]
    steps=transitions(image);target=transitions(q)
    changed=[i+1 for i in range(167) if steps[i]!=target[i]]
    assert changed==[166] and steps[165]==0 and target[165]==3 and target[166]==5
    assert image[:166]==q[:166] and canonical(image[:168])!=canonical(q[:168])
    def switch(u):
        v=u^q[178]
        if (v>>2^v>>3)&1:v^=12
        return v^q[178]
    assert [switch(v) for v in q[178:]]==z[178:]
    result=dict(core=167,archive_source_index=3186,archive_source=first["source_label"],source=source,axis_map=perm,translation=shift,
                omitted_axes=[0,3,5],retained_transition_edits=[dict(position_one_based=166,old=0,new=3)],common_prefix_edges_with_source=165,
                common_prefix_edges_of_two_targets=178,suffix_swap_axes=[2,3],target_indices=[3752,3753],target_paths=out,
                transition_suffixes_after_core=[transitions(v)[167:] for v in out])
    save(folder/"construction.json",result)
    print("Two 189-edge snakes verified, one retained symbol changed, 22-edge tails:",result["transition_suffixes_after_core"])

if __name__=="__main__":main()
