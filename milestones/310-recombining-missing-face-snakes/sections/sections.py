"""Find marked five-faces and induced nine-dimensional sections in higher-dimensional donors."""
import argparse
from collections import Counter
import csv
from io import TextIOWrapper
from itertools import combinations
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]
sys.path.insert(0,str(M/"309-rebuilding-the-missing-face/transplant"))
from scan import CSC, orbit


def main(n,start,count):
    paths=[]
    index=0
    with ZipFile(M.parent/"work/record_snakes.csv.zip") as archive,archive.open("record_snakes.csv") as raw:
        for r in csv.DictReader(TextIOWrapper(raw,encoding="ascii")):
            if int(r["n"])!=n:continue
            if index>=start:
                paths.append(list(map(int,r["vertices"].split())))
                if len(paths)>=count:break
            index+=1
    assert paths
    cases=[]
    histogram=Counter()
    with TemporaryDirectory() as tmp:
        w=Path(tmp);exe=w/"sections.exe"
        subprocess.run([str(CSC),"/nologo","/optimize+",f"/out:{exe}",str(HERE/"Sections.cs")],check=True)
        data=w/"paths";masks=w/"masks";out=w/"found"
        data.write_text("".join(",".join(map(str,p))+"\n" for p in paths),encoding="ascii")
        masks.write_text("\n".join(map(str,orbit())),encoding="ascii")
        subprocess.run([str(exe),str(n),str(data),str(masks),str(out)],check=True)
        for line in out.read_text().splitlines():
            i,face,base,pattern=map(int,line.split())
            free=[j for j in range(n) if face>>j&1]
            other=[j for j in range(n) if not (face>>j&1)]
            p=paths[i]
            for four in combinations(other,4):
                axes=free+list(four)
                cut=sum(1<<j for j in axes)
                runs=[];inside=False
                for v in p:
                    if (v^base)&~cut:
                        inside=False
                        continue
                    if not inside:runs.append([])
                    inside=True
                    runs[-1].append(sum((((v^base)>>a)&1)<<j for j,a in enumerate(axes)))
                assert sum(1<<v for run in runs for v in run if v<32)==pattern
                occupied=sum(map(len,runs))
                histogram[occupied]+=1
                cases.append(dict(source=start+i,face=face,base=base,additional_axes=four,pattern=pattern,
                                  occupied=occupied,runs=runs))
    name=HERE/f"q{n}-{start}-{len(paths)}.json"
    name.write_text(json.dumps(dict(n=n,sources=len(paths),start=start,marked_sections=len(cases),
                                    histogram=histogram,sections=cases),separators=(",",":"))+"\n",encoding="ascii")
    print(n,len(paths),"sections",len(cases),sorted(histogram.items()),flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    for key in ("n","start","count"):ap.add_argument(key,type=int)
    main(**vars(ap.parse_args()))
