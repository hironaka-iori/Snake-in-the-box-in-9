"""Inspect the entire catalogue of 6,558 recognised 188-edge snakes for the marked face."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
M = HERE.parents[1]
PREVIOUS = M / "309-rebuilding-the-missing-face/transplant"
sys.path.insert(0,str(M / "300-recutting-188/free"))
from lift import source_rows
sys.path.insert(0,str(PREVIOUS))
from scan import CSC, orbit
from witness import canonical_frame, checked


def main():
    paths = [r["path"] for r in source_rows(M/"300-recutting-188/level-1.json.gz") if len(r["path"])==189]
    assert len(paths)==6558
    hits=[]
    with TemporaryDirectory() as temporary:
        work=Path(temporary)
        exe=work/"presence.exe"
        subprocess.run([CSC,"/nologo","/optimize+",f"/out:{exe}",PREVIOUS/"Presence.cs"],check=True)
        data=work/"paths"
        data.write_text("".join(",".join(map(str,p))+"\n" for p in paths),encoding="ascii")
        masks=work/"masks"
        masks.write_text("\n".join(map(str,orbit())),encoding="ascii")
        found=work/"found"
        subprocess.run([exe,data,masks,found],check=True)
        for line in found.read_text().splitlines():
            i,axes,base,mask=map(int,line.split())
            row=dict(source=i,axes=axes,fixed=base,mask=mask)
            q,_,_,_=canonical_frame(paths[i],row,9)
            checked(q,9)
            assert sum(1<<v for v in q if v<32)==434365980
            hits.append(dict(vertices=q,**row))
    (HERE/"recognised-188-faces.json").write_text(json.dumps(dict(paths=len(paths),faces_per_path=2016,occurrences=hits),separators=(",",":"))+"\n",encoding="ascii")
    print(len(paths),len(hits))


if __name__=="__main__":
    main()
