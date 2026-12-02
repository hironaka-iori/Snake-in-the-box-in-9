"""Replay each completed regional exclusion using the independent full-cube verifier."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile
from rebuild import HERE,PREV,NATIVE,CSC


def main():
    p=[r["vertices"] for r in json.loads((PREV/"facets/seeds-185-target-185.json").read_bytes())["witnesses"] if r["edges"]==187]
    report=[]
    with TemporaryDirectory() as temporary:
        w=Path(temporary)
        donors=w/"donors"
        donors.write_text("".join(" ".join(map(str,q))+"\n" for q in p),encoding="ascii")
        for file in sorted(HERE.glob("*-target-*.json")):
            record=json.loads(file.read_bytes())
            marker="(v&faceMask)!=faceValue"
            verifier=(NATIVE.parent/"patch_audit.cs").read_text(encoding="ascii")
            assert verifier.count(marker)==3
            rule=marker if record["kind"]=="face" else "colour[v&faceMask]!=faceValue"
            verifier=verifier.replace(marker,"(v<32 || "+rule+")")
            src=w/"Replay.cs";src.write_text(verifier,encoding="ascii")
            exe=w/"replay.exe"
            subprocess.run([str(CSC),"/nologo","/optimize+",f"/out:{exe}",str(src)],check=True)
            jobs=w/"jobs"
            count=nodes=0
            with jobs.open("w",encoding="ascii") as f,ZipFile(file.with_name(file.stem+"-trees.zip")) as z:
                for i,row in enumerate(record["jobs"]):
                    if row.get("status")!="excluded":continue
                    tree=z.read(str(i)).decode("ascii")
                    print(row["seeds"][0],9,row["mask"],row["bits"],record["target"],tree,i,file=f)
                    count+=1;nodes+=row["nodes"]
            nc,nn,pn,early=map(int,subprocess.check_output([str(exe),str(donors),str(jobs)],text=True).split())
            assert (nc,nn)==(count,nodes)
            report.append(dict(file=file.name,sha256=sha256(file.read_bytes()).hexdigest(),
                               exclusions=count,nodes=nodes,propagated_nodes=pn,earlier_contradictions=early))
    (HERE/"replay.json").write_text(json.dumps(report,indent=2)+"\n",encoding="ascii")
    print([(r["exclusions"],r["nodes"]) for r in report])


if __name__=="__main__":main()
