"""Rebuild both arms independently, place their join and grow both tips."""
import argparse
import json
import subprocess
import sys
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
M = HERE.parents[1]
JOIN = M / "306-joining-interior-segments" / "joins"
sys.path.insert(0, str(JOIN))
from anchor import bank, save, shape, verify, once, CSC, LAST
from assemble import directed, steps


def provenance(q, donors, dim, mode, slack, blocks):
    """Match a placed arm to one modified source interval and its rigid map."""
    goal=steps(q);index={}
    for donor, p in donors.items():
        width = len(q)-1
        offsets = range(len(p)-width)
        for off in offsets:
            gap=min(off,len(p)-1-width-off)
            if mode=="terminal" and gap!=0 or mode=="rim" and gap>slack:continue
            literal = p[off:off+width+1]
            for rev in (False,True):
                seg=literal[::-1] if rev else literal
                w=steps(seg);index.setdefault(directed(w),(donor,off,rev,w))
    def candidates():
        yield goal,None
        for k,a in enumerate(goal):
            for b in range(dim):
                if a!=b:yield goal[:k]+[b]+goal[k+1:],dict(steps=[k],axes=[a,b])
        for a in range(dim):
            for b in range(a):
                sw=[b if x==a else a if x==b else x for x in goal]
                for k in range(1,len(goal)):yield goal[:k]+sw[k:],dict(pivot=k,axes=[a,b])
                if blocks:
                    changed=[j for j in range(len(goal)) if goal[j]!=sw[j]]
                    for i,k in enumerate(changed):
                        for j in changed[:i]:
                            v=goal.copy();v[k]=sw[k];v[j]=sw[j]
                            yield v,dict(steps=[j,k],axes=[a,b])
    for altered,change in candidates():
        info=index.get(directed(altered))
        if info is None:continue
        donor,off,rev,w=info;perm=dict(zip(w,altered))
        unused=iter(sorted(set(range(dim))-set(perm.values())))
        pi=[perm[x] if x in perm else next(unused) for x in range(dim)]
        actual=[pi[s] for s in w];assert actual==altered
        if change:
            a,b=change["axes"];positions=change["steps"] if "steps" in change else range(change["pivot"],len(actual))
            for j in positions:actual[j]=b if actual[j]==a else a if actual[j]==b else actual[j]
        rebuilt=[q[0]]
        for x in actual:rebuilt.append(rebuilt[-1]^(1<<x))
        assert rebuilt==q
        return dict(donor=donor,offset=off,reversed=rev,change_after_relabelling=change,axes=pi,placed_root=q[0])
    raise ValueError("Could not recover the two-arm construction")


def run(a):
    dim,limit,donors,archive=bank("outside8" if a.bank=="outside8" else "all")
    archive_names={shape(p):k for k,p in donors.items()}
    if dim==9:
        donors={k:p for k,p in donors.items() if k.startswith("191:")}
        exits=json.loads((M/"307-escaping-the-projection-family/threshold/167/construction.json").read_bytes())
        donors.update({f"exit:{i}":p for i,p in enumerate(exits["target_paths"])})
        if a.bank=="exits":donors={k:p for k,p in donors.items() if k.startswith("exit:")}
    assert 0<a.cut<=a.base-a.cut<=a.base<=limit
    out=HERE/(f"{a.bank}-{a.mode}-{a.rebuild}-{a.cut}-{a.base-a.cut}"+("-blocks" if a.blocks else ""))
    out.mkdir(exist_ok=True)
    src=(M/"301-arbitrary-cut-arms/Replay.cs").read_text()
    src=once(src,"class Replay {","partial class Replay {")
    src=once(src,"public bool Fits(Bands room){","public int At(int d){return d==9?last:(int)((low>>(8*(d-1)))&255UL);}\n        public bool Fits(Bands room){")
    start=src.index("if(shapes.Add(key)) {");end=src.index("return;",start)
    src=src[:start]+"ExtendCore(q,key);\n            "+src[end:]
    ix=(LAST/"bridges/Tight.cs").read_text()
    ix=once(ix,"Join(longer,shorter[index]);mask^=bit;\n                    if(placements!=0)return;",
            "Join(longer,shorter[index]);mask^=bit;\n                    if(winner)return;")
    reg=once((LAST/"construct/Regrow.cs").read_text(),"if(leftLength<rightLength)Array.Reverse(q);","Array.Reverse(q);")
    reg=once(reg,"bool retain=!known || matched[len]==1;","bool retain=(n==9 && !known) || len==limit && fresh[len]==1 || high.Count==1;")
    reg=once(reg,"bool known=archive.Contains(key);","bool known=archive.Contains(key); if(n==9 && allowBlocks && known)resultKeys.WriteLine(key);")
    ann=(JOIN/"Anchor.cs").read_text()
    ann=once(ann,"Segments(paths,cut,false)","Rebuilt(paths,cut)")
    ann=once(ann,"Segments(paths,target-cut,false).OrderBy(s=>s,StringComparer.Ordinal).ToArray()",
               "cut==target-cut?small:Rebuilt(paths,target-cut).OrderBy(s=>s,StringComparer.Ordinal).ToArray()")
    ann=once(ann,"if(File.Exists(prefix+\".txt\"))continue;","")
    ann=once(ann,'File.Move(prefix+".pending",prefix+".txt");',
             'if(File.Exists(prefix+".txt"))File.Replace(prefix+".pending",prefix+".txt",null);else File.Move(prefix+".pending",prefix+".txt");')
    changes=HERE/"ArmChanges.cs"
    with TemporaryDirectory() as raw:
        w=Path(raw)
        source={"Base.cs":src,"Index.cs":ix,"Grow.cs":reg,"Anchor.cs":ann}
        files=[]
        for name,body in source.items():
            f=w/name;f.write_text(body,encoding="ascii");files.append(f)
        exe=w/"splice.exe";data=w/"donors";known=w/"known"
        data.write_text("".join(",".join(map(str,p))+"\n" for p in donors.values()),encoding="ascii")
        known.write_text("\n".join(sorted(archive)),encoding="ascii")
        subprocess.run([CSC,"/nologo","/optimize+","/main:SpliceMain",f"/out:{exe}",*files,changes],check=True)
        subprocess.run(list(map(str,[exe,data,known,dim,a.base,limit,a.cut,1800,out,a.mode,a.rebuild,
                                     "blocks" if a.blocks else "single",w/"keys"])),check=True)
        reached=sorted(archive_names[s] for s in (w/"keys").read_text().splitlines())
        hashes={k:sha256(v.encode()).hexdigest() for k,v in source.items()}
        hashes.update(changes=sha256(changes.read_bytes()).hexdigest(),donors=sha256(data.read_bytes()).hexdigest())
    prefix=out/f"{a.cut:03}"
    counts,known,other=[list(map(int,s.split())) for s in prefix.with_suffix(".txt").read_text().splitlines()]
    arm_counts=[list(map(int,s.split())) for s in (out/"arms.txt").read_text().splitlines()]
    assert counts[4]==counts[2]*counts[3] or dim==9 and other[-1]
    result=dict(dimension=dim,target=limit,base=a.base,cut=a.cut,bank=list(donors),mode=a.mode,rebuild=a.rebuild,
            arbitrary_translated_blocks=a.blocks,arm_counts=arm_counts,counts=dict(zip(("left","right","left_shapes","right_shapes","pairs","radial","coordinate","permutation_nodes","placements","expanded","cache_resets","free_visits"),counts)),
            known=known,other=other,complete=counts[4]==counts[2]*counts[3],hashes=hashes,examples=[])
    if dim==9 and a.blocks:
        assert len(reached)==sum(known) and len(reached)==len(set(reached))
        result["archive_ids_reached"]=reached
    for s in prefix.with_suffix(".paths").read_text().splitlines():
        left,x,y,right,key,seq=s.split();left,x,y,right=map(int,[left,x,y,right]);
        q=list(map(int,seq.split(",")));verify(q,dim)
        assert len(q)-1==left+x+y+right and key==shape(q)
        row=dict(free=[left,right],vertices=q)
        if len(q)==limit+1:
            if dim==9:save(HERE.parent/"longer-snake.json",row)
            row["left_source"]=provenance(q[left:left+x+1][::-1],donors,dim,a.mode,limit-a.base,a.blocks)
            row["right_source"]=provenance(q[left+x:left+x+y+1],donors,dim,a.mode,limit-a.base,a.blocks)
            if dim==9:save(HERE.parent/"longer-snake.json",row)
        result["examples"].append(row)
    save(out.with_suffix(".json"),result)
    print(arm_counts,counts,known,other,flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("bank",choices=["outside8","records","exits"])
    parser.add_argument("base",type=int);parser.add_argument("cut",type=int)
    parser.add_argument("mode",choices=["terminal","rim","any"])
    parser.add_argument("rebuild",choices=["all","fresh"])
    parser.add_argument("--blocks",action="store_true")
    run(parser.parse_args())
