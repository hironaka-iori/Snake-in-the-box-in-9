"""Rebuild any three chosen coordinates on the selected defective interval lifts."""
from math import comb
from pathlib import Path
import json
import sys
import subprocess
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]
OLD=M/"312-lifting-a-donor-interval"
sys.path.insert(0,str(OLD/"theory"))
from copies import CSC,inputs,check


def main(bank,start,stop,defects,budget):
    n,donors=inputs(bank)
    donors=donors[start:stop]
    previous=[0]*6
    with TemporaryDirectory() as tmp:
        w=Path(tmp)
        src=w/"Colour.cs"
        original=(M/"306-joining-interior-segments/colour/Colour.cs").read_text(encoding="ascii")
        assert original.count("class Colour {")==1
        src.write_text(original.replace("class Colour {","partial class Colour {"),encoding="ascii")
        exe=w/"trace.exe"; inputs_file=w/"input"; output=w/"paths"; stats=w/"rows"
        files=[src, OLD/"lifts/Lifts.cs",OLD/"lifts/Two.cs",OLD/"theory/Copies.cs",HERE/"Trace.cs"]
        subprocess.run([str(CSC),"/nologo","/optimize+","/main:TraceRoot",f"/out:{exe}",*map(str,files)],check=True)
        inputs_file.write_text("".join(",".join(map(str,p))+"\n" for p in donors),encoding="ascii")
        subprocess.run(list(map(str,[exe,inputs_file,n,output,stats,defects,budget])),check=True)
        paths=[]
        for line in output.read_text().splitlines():
            tag,i,mask,left,right,bit,sequence=line.split()
            assert tag=="PATH"
            i,mask,left,right,bit=map(int,(i,mask,left,right,bit))
            p=donors[i];q=list(map(int,sequence.split(",")))
            comparison=p[:left+1]+[v^bit for v in p[left:right+1]]+p[right:]
            assert mask.bit_count()==3 and len(q)==len(comparison)==len(p)+2
            assert all(((a^b)&~mask)==0 for a,b in zip(q,comparison))
            pairs=check(q,n)
            paths.append(dict(donor=start+i,edges=len(q)-1,free_axes=mask,interval=[left,right],
                              translation=bit,vertices=q,verified_pairs=pairs))
        rows=[]
        for line in stats.read_text().splitlines():
            i,walks,*total=map(int,line.split())
            delta=[v-u for v,u in zip(total,previous)]
            assert sum(delta[1:5])==delta[0] and (paths or delta[0]==walks*comb(n,3))
            rows.append([i+start,walks,*delta]);previous=total
        assert paths or len(rows)==len(donors)
    result=dict(bank=bank,start=start,stop=stop,selection=defects,node_cap_per_chart=budget,
                totals=previous,columns=["donor","walks","charts","loop","uncolourable","capped","witness","nodes"],
                rows=rows,paths=paths)
    (HERE/f"trace-{bank}-{start}-{stop}-d{defects}-{budget}.json").write_text(json.dumps(result,separators=(",",":"))+"\n",encoding="ascii")
    print(bank,sum(r[1] for r in rows),previous,[p["edges"] for p in paths])


if __name__=="__main__":
    main(sys.argv[1],*map(int,sys.argv[2:]))
