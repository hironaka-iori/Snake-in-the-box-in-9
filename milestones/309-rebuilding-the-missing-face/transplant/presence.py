"""Compare the transplanted witness with the full near-record catalogue."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from scan import HERE,CSC,orbit,donors,vertices,save
from witness import checked

def main():
    groups=["records","near190","pool189"];masks=orbit();summary={}
    with TemporaryDirectory() as raw:
        w=Path(raw);exe=w/"scan.exe";f=w/"source";orb=w/"orbit";out=w/"result"
        orb.write_text("\n".join(map(str,masks)))
        subprocess.run([CSC,"/nologo","/optimize+",f"/out:{exe}",HERE/"Presence.cs"],check=True)
        for g in groups:
            n,rows=donors(g);f.write_text("".join(",".join(map(str,q))+"\n" for q in rows))
            subprocess.run([exe,f,orb,out],check=True)
            hits=[]
            for line in out.read_text().splitlines():
                i,a,b,m=map(int,line.split());q=rows[i];checked(q,n)
                assert {v for v in q if v&~a==b}==set(vertices(m,a,b))
                hits.append(dict(source=i,axes=a,fixed=b,mask=m))
            summary[g]=dict(sources=len(rows),face_placements=len(rows)*2016,occurrences=hits)
            print(g,len(rows),len(hits),flush=True)
    save(HERE/"archived-presence.json",summary)
if __name__=="__main__":main()
