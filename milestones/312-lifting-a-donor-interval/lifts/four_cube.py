"""Compare every candidate placement against the complete optimal path list in Q4."""
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import combinations
from lift import HERE,CSC,checked,key,save

def paths(length):
    result=[]
    def extend(q):
        if len(q)==length+1:result.append(tuple(q));return
        for a in range(4):
            v=q[-1]^(1<<a)
            if v not in q and all((u^v).bit_count()>1 for u in q[:-1]):
                extend(q+[v])
    extend([0])
    return result

def main():
    short={}
    for q in paths(5):short.setdefault(key(q),q)
    parents=list(short.values());longs=paths(7);maskpairs=list(combinations(range(8),2))
    # Each key fixes six chronological positions. All labelled orientations,
    # translations and both possible omitted positions occur in the library.
    dictionaries={ij:{} for ij in maskpairs};single=[set() for _ in range(8)]
    for q0 in longs:
        for d in range(16):
            q=tuple(v^d for v in q0)
            for ij,table in dictionaries.items():table.setdefault(tuple(v for j,v in enumerate(q) if j not in ij),q)
            for z,table in enumerate(single):table.add(q[:z]+q[z+1:])
    with TemporaryDirectory() as raw:
        w=Path(raw);p=w/"paths";exe=w/"lift.exe";o=w/"wins";s=w/"counts"
        p.write_text("\n".join(",".join(map(str,q)) for q in parents))
        subprocess.run([CSC,"/nologo","/optimize+",f"/out:{exe}",HERE/"Lifts.cs",HERE/"Two.cs"],check=True)
        subprocess.run(list(map(str,[exe,p,4,0,o,s,2,1])),check=True)
        native={}
        for line in o.read_text().splitlines():
            j,b,l,r,edits,c,vs=line.split()
            shape=(int(j),int(b),int(l),int(r));q=tuple(map(int,vs.split(",")));checked(q,4)
            assert shape not in native;native[shape]=q
        oracle={};total=0;special={}
        for j,q in enumerate(parents):
            for a in range(4):
                b=1<<a
                for l in range(6):
                    for r in range(l,6):
                        total+=1;walk=q[:l+1]+tuple(v^b for v in q[l:r+1])+q[r:]
                        candidates=[]
                        for ij,table in dictionaries.items():
                            result=table.get(tuple(v for k,v in enumerate(walk) if k not in ij))
                            if result is not None:candidates.append(result)
                        if not candidates:continue
                        shape=(j,b,l,r);oracle[shape]=True
                        if any(walk[:z]+walk[z+1:] in single[z] for z in range(8)):continue
                        chosen=native[shape];edits=[i for i,(v,w) in enumerate(zip(walk,chosen)) if v!=w]
                        if len(edits)!=2:continue
                        kind="adjacent" if edits[0]+1==edits[1] else "separated"
                        if kind not in special:special[kind]=dict(source_vertices=q,bit=b,interval=[l,r],edits=edits,
                            intermediate=walk,vertices=chosen)
        assert set(oracle)==set(native)
        save(HERE/"four-cube.json",dict(donor_shapes=len(parents),labelled_target_paths=len(longs)*16,
            all_lifts=total,admissible=len(native),excluded=total-len(native),two_position_examples=special))
        print(len(parents),len(longs)*16,total,len(native),list(special),flush=True)

if __name__=="__main__":main()
