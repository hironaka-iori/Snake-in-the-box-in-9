"""Describe two one-defect walks and exhaust two successive arm-transition moves."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from witness_audit import HERE, check_path
from escape import bridges
from bridge import parent

CSC=Path("C:/Windows/Microsoft.NET/Framework64/v4.0.30319/csc.exe")


def contained(walk):
    vertices=set(walk)
    neighbours={v:{v^(1<<i) for i in range(9)} & vertices for v in vertices}
    longest=[]
    oriented_count=0
    partial=[]
    def visit(v,previous):
        nonlocal longest,oriented_count
        partial.append(v)
        if len(partial)>len(longest):
            longest=partial[:]
            oriented_count=0
        if len(partial)==len(longest):oriented_count+=1
        for w in sorted(neighbours[v]-previous):
            if not neighbours[w]&previous:
                visit(w,previous|{v})
        partial.pop()
    for v in sorted(vertices):visit(v,set())
    check_path(longest)
    return dict(edges=len(longest)-1,order=longest,
                optimal_unoriented_orders=oriented_count//2 if len(longest)>1 else oriented_count)


def main():
    runs=json.loads((HERE/"repair-walk.json").read_bytes())["jobs"]
    middles=bridges()
    reference,lo,hi=parent()
    if reference[lo:hi+1]!=middles[48]:
        lo,hi=len(reference)-1-hi,len(reference)-1-lo
        reference=reference[::-1]
    assert reference[lo:hi+1]==middles[48]
    check_path(reference)
    dossier={}
    with TemporaryDirectory(prefix="snake296-exact-walk-") as temp:
        tmp=Path(temp)
        exe=tmp/"diagnostic.exe"
        source=HERE/"repair_walk_diag.cs"
        subprocess.run([str(CSC),"/nologo","/optimize+","/out:"+str(exe),str(source)],check=True)
        for bridge,target in [(48,192),(305,190)]:
            earlier,=[r for r in runs if r["bridge"]==bridge and r["target"]==target]
            trial=reference[:lo]+middles[bridge]+reference[hi+1:]
            seed=tmp/"input.txt"
            seed.write_text(" ".join(map(str,trial)),encoding="ascii")
            out=tmp/"computed.txt"
            subprocess.run([str(exe),str(seed),str(out),str(lo),str(hi),str(target),str(earlier["seed"])],check=True)
            raw=out.read_text(encoding="utf8").splitlines()
            walk=list(map(int,raw[0].split()))
            count,firstmin,neutral,pairs,cancel,zero,one,other_min,other_count=map(int,raw[1].split())
            assert len(walk)==target+1 and all((a^b).bit_count()==1 for a,b in zip(walk,walk[1:]))
            index=walk.index(middles[bridge][0])
            assert walk[index:index+len(middles[bridge])]==middles[bridge]
            initial=earlier["initial_neighbourhood"]
            assert (count,firstmin,neutral)==(initial["moves"],initial["minimum_defects"],initial["equal_score"])
            assert cancel==count and pairs>=cancel and one>=cancel
            record={"type":"walk","attempted_edges":target,"sequence":walk,
                    "duplicates":[[i,j,walk[i]] for j in range(len(walk)) for i in range(j) if walk[i]==walk[j]],
                    "chords":[dict(indices=[i,j],vertices=[walk[i],walk[j]])
                              for j in range(len(walk)) for i in range(j-1) if (walk[i]^walk[j]).bit_count()==1]}
            assert not record["duplicates"] and len(record["chords"])==1
            i,j=record["chords"][0]["indices"]
            optimum=contained(walk)
            # The induced graph consists of a cycle and two paths attached at the chord endpoints.
            expected=max(i+1+target-j,max(i,target-j)+(j-i-1))
            assert optimum["edges"]==expected
            original_start=walk.index(reference[0]) if reference[0] in walk else None
            retains_original=(original_start is not None and walk[original_start:original_start+len(reference)]==reference)
            row=dict(bridge=bridge,seed=earlier["seed"],starting_walk=record,
                     retains_unmodified_190_edge_donor=retains_original,
                     retained_donor_indices=[original_start,original_start+190] if retains_original else None,
                     longest_contained_snake=optimum,
                     first_moves=dict(count=count,minimum_defects=firstmin,equal_to_start=neutral),
                     ordered_move_pairs=dict(count=pairs,return_to_initial_walk=cancel,
                         zero_defects=zero,one_defect=one,minimum_defects=0 if zero else 1,
                         attaining_minimum=zero if zero else one,
                         nonreturn_minimum_defects=other_min,nonreturn_attaining_minimum=other_count))
            if zero:
                witness=list(map(int,raw[2].split()))
                check_path(witness)
                k=witness.index(middles[bridge][0])
                assert len(witness)==target+1 and witness[k:k+len(middles[bridge])]==middles[bridge]
                row["two_move_witness"]=dict(edges=target,path=witness)
            else:
                assert len(raw)==2
            dossier[str(bridge)]=row
            result=dict(native_sha256=sha256(source.read_bytes()).hexdigest(),walks=dossier)
            dest=HERE/"repair-walk-diagnostic.json"
            temporary=dest.with_suffix(".tmp")
            temporary.write_text(json.dumps(result,separators=(",",":"))+"\n",encoding="utf8")
            temporary.replace(dest)
            print(bridge,optimum["edges"],pairs,zero,one,other_min,flush=True)


if __name__=="__main__":main()
