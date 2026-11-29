"""For the remaining parity, partition by the two adjacent old vertices of the 91-edge interval."""
from pathlib import Path
from tempfile import TemporaryDirectory
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(next(HERE.parent.glob("283-*"))))
from search import compact, parent, read, rebuild, save, solve
if __name__=="__main__":
    m=parent()
    core=m[3:-3]
    cases=read(HERE/"decisions.json")
    prior=cases["central-91"]
    assert prior["core"]==[m[2]]+core+[m[-3]] and all(r["status"]=="excluded" for r in prior["cases"].values())
    group={}
    with TemporaryDirectory() as tmp:
        scratch=Path(tmp)
        tools=rebuild.masks.compilers(scratch)
        for key,required,forbidden in [("left-absent",[],[m[2]]),("left-only",[m[2]],[m[-3]])]:
            row=solve(core,192,1,HERE,scratch,tools[0],45,required,forbidden)
            compact(core,row,HERE,scratch,*tools)
            group[key]=row
            save(HERE/"branches.json",group)
            print(key,row["status"],flush=True)
            if row["status"]=="witness":break
