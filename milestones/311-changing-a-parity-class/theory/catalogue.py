"""Index all six-dimensional sections of the 1,630 seven-dimensional layer orbits."""
import gzip
import hashlib
import json
from pathlib import Path
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory
from layers61 import HERE,MILESTONES

sys.path.insert(0,str(MILESTONES/"308-rebuilding-two-arms"/"theory"))
from face_pairs import CSC


def compress(source,dest):
    with open(source,"rb") as src,open(dest,"wb") as raw:
        with gzip.GzipFile(filename="",fileobj=raw,mode="wb",mtime=0) as gz:
            shutil.copyfileobj(src,gz)


def main():
    records=json.loads((HERE/"layers61.json").read_bytes())["rows"]
    with TemporaryDirectory() as raw:
        work=Path(raw);source=HERE/"SectionCatalogue.cs";exe=work/"sections.exe"
        inp=work/"layers";out=work/"sections";charts=work/"charts"
        inp.write_text("".join(f"{int(r['mask'])&((1<<64)-1)} {int(r['mask'])>>64}\n" for r in records))
        subprocess.run([str(CSC),"/nologo","/optimize+","/out:"+str(exe),str(source)],check=True)
        subprocess.run([str(exe),str(inp),str(out),str(charts)],check=True)
        fields=[]
        with out.open("rb") as f:
            count,=struct.unpack("<I",f.read(4))
            for _ in range(count):
                a,stabiliser,completions=struct.unpack("<QII",f.read(16))
                fields.append((a.bit_count(),stabiliser,completions))
                f.seek(completions*10,1)
        sizes={}
        for size,stab,num in fields:
            stats=sizes.setdefault(size,dict(section_orbits=0,normalised_pairs=0,labelled=0))
            stats["section_orbits"]+=1;stats["normalised_pairs"]+=num;stats["labelled"]+=46080//stab*num
        assert sum(x["labelled"] for x in sizes.values())==397775616
        compress(out,HERE/"sections.bin.gz");compress(charts,HERE/"placements.txt.gz")
    report=dict(compiler_source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),layers=len(records),
                marked_cuts=14*len(records),section_types=len(fields),by_section_size=sizes)
    (HERE/"sections.json").write_text(json.dumps(report,indent=2)+"\n")
    print(report,flush=True)


if __name__=="__main__":main()
