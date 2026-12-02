"""Use all saturated Q7 masks as the compatibility graph on saturated Q6 fibres."""
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import combinations
import json,subprocess,sys
HERE=Path(__file__).resolve().parent;M=HERE.parents[1];OLD=M/"308-rebuilding-two-arms/theory"
sys.path.insert(0,str(OLD))
from saturated import Cube
CSC=Path("C:/Windows/Microsoft.NET/Framework64/v4.0.30319/csc.exe")

def tables():
    data=json.loads((OLD/"saturated.json").read_bytes())
    reps=[int(r["mask"]) for r in data["6"]["orbits"]];cube=Cube(6)
    masks=sorted(set.union(*(cube.orbit(r) for r in reps)));idx={m:i for i,m in enumerate(masks)}
    seven=Cube(7);pairs=sorted(set.union(*(seven.orbit(int(r["mask"])) for r in data["7"]["orbits"])))
    assert (len(masks),len(pairs))==(4454,9424)
    links=[[] for m in masks];full=(1<<64)-1
    for q in pairs:links[idx[q&full]].append(idx[q>>64])
    assert all((m^full) in idx and idx[m^full] in links[i] for i,m in enumerate(masks))
    return masks,links,[idx[r] for r in reps]

def main():
    masks,links,reps=tables()
    with TemporaryDirectory() as raw:
        w=Path(raw);p=w/"m";e=w/"links";roots=w/"r";exe=w/"stack.exe";out=w/"out"
        p.write_text("\n".join(map(str,masks)));e.write_text("\n".join(",".join(map(str,sorted(q))) for q in links))
        roots.write_text(",".join(map(str,reps)))
        subprocess.run([CSC,"/nologo","/optimize+",f"/out:{exe}",HERE/"Stacks.cs"],check=True)
        subprocess.run(list(map(str,[exe,p,e,roots,out])),check=True)
        rows=[]
        for line in out.read_text().splitlines():
            distance,total,active,maximum,nconnected,upper,ex=line.split()
            rows.append(dict(omitted_distance=int(distance),connected_projection_charts=int(total),full_axis_charts=int(active),
                maximum_component_in_full_axis_charts=int(maximum),connected_190subsets_possible=int(nconnected),
                largest_component_bound=int(upper),example=[int(x) for x in ex.split(",")] if ex!="-" else []))
        save=dict(q6_masks=len(masks),q7_pairs=sum(map(len,links)),root_orbits=len(reps),rows=rows)
        (HERE/"six-stacks.json").write_text(json.dumps(save,separators=(",",":"))+"\n")
        print(save,flush=True)
if __name__=="__main__":main()
