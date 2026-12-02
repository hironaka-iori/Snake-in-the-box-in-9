"""Compare literal shared intervals and exhaust ordinary two-ended regrowth."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import runpy
from hashlib import sha256
driver=runpy.run_path(str(Path(__file__).with_name("search.py")))
HERE,initial,read,save,bank,key,verify,previous,CSC=[driver[k] for k in ("HERE","initial","read","save","bank","key","verify","previous","CSC")]

def steps(q):
    return [x^y for x,y in zip(q,q[1:])]

def name(seq):
    d={};return [d.setdefault(a,len(d)) for a in seq]

def main():
    donors,_=initial();initial189=set(map(key,donors))
    refs=initial189|{key(q) for q in bank("all")[2].values()}
    probe=read(HERE/"167"/"construction.json")["target_paths"]
    with TemporaryDirectory() as raw:
        w=Path(raw);a=w/"probes";b=w/"donors";out=w/"out";exe=w/"literal.exe"
        for f,rows in [(a,probe),(b,donors)]:
            f.write_text("\n".join(",".join(map(str,q)) for q in rows)+"\n",encoding="ascii")
        subprocess.run([CSC,"/nologo","/optimize+",f"/out:{exe}",HERE/"Literal.cs"],check=True)
        subprocess.run([exe,a,b,out],check=True)
        alignments=[]
        for line in out.read_text().splitlines():
            ix,length,s,rev,o,p=map(int,line.split())
            original=donors[s][::-1] if rev else donors[s]
            assert length>=165 and name(steps(original[o:o+length+1]))==name(steps(probe[ix][p:p+length+1]))
            alignments.append(dict(target=ix,maximum=length,source=s,reversed=bool(rev),source_offset=o,target_offset=p))
        assert len(alignments)==2
        save(HERE/"literal-matches.json",dict(source_sha256=sha256((HERE/"Literal.cs").read_bytes()).hexdigest(),alignments=alignments))
        base,grow=previous["sources"]()
        for f,s in [("Base.cs",base),("Grow.cs",grow)]: (w/f).write_text(s,encoding="ascii")
        exe=w/"regrow.exe";ref=w/"refs";ref.write_text("\n".join("".join(map(str,k)) for k in sorted(refs))+"\n",encoding="ascii")
        subprocess.run([CSC,"/nologo","/optimize+","/main:LiteralEntry",f"/out:{exe}",w/"Base.cs",w/"Grow.cs",HERE/"LiteralGrowth.cs"],check=True)
        for core in (167,166,165):
            subprocess.run([exe,b,ref,str(core),out],check=True)
            hits=[]
            for line in out.read_text().splitlines():
                chunks=line.split()
                if chunks[0]=="TOTAL":
                    charts,distinct,nodes=map(int,chunks[1:4]);known,fresh=[list(map(int,q.split(","))) for q in chunks[4:]];continue
                assert chunks[0]=="PATH";ix,_,off,l,r=map(int,chunks[1:6]);q=list(map(int,chunks[6].split(",")));verify(q,9)
                assert q[l:l+core+1]==donors[ix][off:off+core+1] and len(q)==l+core+r+1
                if key(q) not in refs:
                    hits.append(dict(source=ix,source_offset=off,free=[l,r],vertices=q))
            assert charts==len(donors)*(190-core) and len(hits)==sum(fresh)
            assert fresh[1:]==[0,0,0] or hits
            save(HERE/f"literal-{core}.json",dict(core=core,source_shapes=len(donors),charts=charts,distinct_within_cache=distinct,
                free_visits=nodes,known_189_to_192=known,new_189_to_192=fresh,witnesses=hits,sha256=sha256((HERE/"LiteralGrowth.cs").read_bytes()).hexdigest()))
            print(core,known,fresh,nodes,flush=True)
        print(alignments,flush=True)
if __name__=="__main__":main()
