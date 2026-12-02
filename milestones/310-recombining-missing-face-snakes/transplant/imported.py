"""Import arbitrary independently placed donor segments into an observed rare-face path."""
import argparse
from tempfile import TemporaryDirectory
from pathlib import Path
import subprocess,sys
from batch import HERE,PREV
from scan import M,RARE,CSC,donors,load,save
from witness import checked,canonical_frame
from high_seeds import key
sys.path.insert(0,str(M/"305-rebuilding-the-middle/bridges"))
from tight import once

def steps(q):
    return [(v^u).bit_length()-1 for v,u in zip(q,q[1:])]

def name(q):
    names={}
    return "".join(str(names.setdefault(x,len(names))) for x in steps(q))

def main(a):
    high=load(PREV/"high-seeds.json");F=set(high["face_vertices"]);inputs=[s["vertices"] for s in high["seeds"]]
    known={key(q) for q in inputs}
    if a.low:
        for r in load(PREV/"two-assembly.json")["examples"]:
            if len(r["vertices"])-1<a.low or key(r["vertices"]) in known:continue
            q=canonical_frame(r["vertices"],r["source"],9)[0];known.add(key(q));inputs.append(q)
    if a.scaffolds:
        candidates=[r["vertices"] for r in load(RARE/"layered-cores.json")["cores"]]
        candidates.extend([load(RARE/"snake-165.json")["vertices"],load(PREV.parent/"grow/snake-172.json")["vertices"]])
        for q in candidates:
            assert {v for v in q if v<32}==F
            if key(q) not in known:inputs.append(q);known.add(key(q))
    if a.complete_short:
        for d in load(HERE/"short-scaffolds.json")["lengths"].values():
            for r in d["representatives"]:
                q=r["vertices"];assert {v for v in q if v<32}==F
                if key(q) not in known:inputs.append(q);known.add(key(q))
    if a.tips:
        for r in load(HERE/"all-26.json")["extra_representatives"]:
            q=r["vertices"];assert {v for v in q if v<32}==F
            if key(q) not in known:inputs.append(q);known.add(key(q))
    for src in a.extra:
        for r in load(HERE/(src+".json"))["examples"]:
            q=r["vertices"]
            if len(q)-1<a.extra_min or key(q) in known:continue
            assert {v for v in q if v<32}==F;inputs.append(q);known.add(key(q))
    sources={}
    for ix,q in enumerate(inputs):
        hits=[i for i,v in enumerate(q) if v in F]
        for l in range(max(0,max(hits)-a.rare),min(min(hits),len(q)-1-a.rare)+1):
            piece=q[l:l+a.rare+1]
            for rev,directed in ((False,piece),(True,piece[::-1])):
                sources.setdefault(name(directed),(ix,l,rev,directed))
    groups=["records","near190"] if a.bank=="all" else ["records","near190","pool189"] if a.bank=="all189" else [a.bank]
    bank=[];labels=[]
    for group in groups:
        _,qs=donors(group);bank.extend(qs);labels.extend((group,i) for i in range(len(qs)))
    src=(M/"301-arbitrary-cut-arms/Replay.cs").read_text()
    src=once(src,"class Replay {","partial class Replay {")
    src=once(src,"public bool Fits(Bands room){","public int At(int d){return d==9?last:(int)((low>>(8*(d-1)))&255UL);}\n        public bool Fits(Bands room){")
    start=src.index("if(shapes.Add(key)) {");end=src.index("return;",start)
    src=src[:start]+"ExtendCore(q,key);\n            "+src[end:]
    ix=(M/"305-rebuilding-the-middle/bridges/Tight.cs").read_text()
    ix=once(ix,"Join(longer,shorter[index]);mask^=bit;\n                    if(placements!=0)return;",
            "Join(longer,shorter[index]);mask^=bit;\n                    if(winner)return;")
    growth=(M/"305-rebuilding-the-middle/construct/Regrow.cs").read_text()
    growth=once(growth,"if(leftLength<rightLength)Array.Reverse(q);","Array.Reverse(q);")
    with TemporaryDirectory() as raw:
        w=Path(raw);files=[]
        for f,text in (("Base.cs",src),("Index.cs",ix),("Grow.cs",growth)):
            p=w/f;p.write_text(text);files.append(p)
        exe=w/"import.exe";words=w/"rare";rows=w/"archive";refs=w/"known";paths=w/"paths";s=w/"s"
        words.write_text("\n".join(sorted(sources)));rows.write_text("\n".join(",".join(map(str,q)) for q in bank))
        refs.write_text("\n".join("".join(map(str,k)) for k in known))
        subprocess.run([CSC,"/nologo","/optimize+","/main:ImportMain",f"/out:{exe}",*files,HERE/"Import.cs"],check=True)
        subprocess.run(list(map(str,[exe,words,rows,refs,a.rare,a.arm,a.record,paths,s])),check=True)
        counts,old,new=[list(map(int,z.split())) for z in s.read_text().splitlines()]
        assert counts[0]==len(sources)
        examples=[];bank_keys={};need=[]
        for line in paths.read_text().splitlines():
            l,h,v,r,k,raw=line.split();l,h,v,r=map(int,(l,h,v,r));q=list(map(int,raw.split(",")));checked(q,9)
            assert len(q)==l+h+v+r+1 and h==a.rare and v==a.arm
            rare=q[l:l+h+1];ix,off,rev,orig=sources[name(rare[::-1])];actual=rare[::-1]
            srcsteps=steps(actual);dststeps=steps(orig);mapping=dict(zip(srcsteps,dststeps))
            missing=iter(sorted(set(range(9))-set(mapping.values())));pi=[mapping[x] if x in mapping else next(missing) for x in range(9)]
            def image(x):return sum(1<<b for k,b in enumerate(pi) if x>>k&1)
            shift=orig[0]^image(actual[0]);frame=[image(x)^shift for x in q]
            assert frame[l:l+h+1][::-1]==orig and {z for z in frame if z<32}==F;checked(frame,9)
            nk=name(frame[l+h:l+h+v+1]);need.append(nk)
            e=dict(edges=len(q)-1,vertices=frame,whole_face=True,free=[l,r],rare_source=[ix,off,rev],rare_window=h,imported_window=v)
            examples.append(e)
            if len(q)>=193:save(HERE.parent/"longer-snake.json",e)
        needed=set(need)
        for label,q in zip(labels,bank):
            if not needed:break
            for off in range(len(q)-a.arm):
                p=q[off:off+a.arm+1]
                for rev,seg in ((False,p),(True,p[::-1])):
                    k=name(seg)
                    if k in needed:bank_keys[k]=[label,off,rev];needed.remove(k)
        assert not needed
        for k,e in zip(need,examples):e["import_source"]=bank_keys[k]
        save(HERE/(a.out+".json"),dict(bank=a.bank,donors=len(bank),rare_parents=len(inputs),include_short_scaffolds=a.scaffolds,
            include_all_shortest_scaffolds=a.complete_short,include_exterior_tips=a.tips,
            additional_sources=a.extra,additional_minimum=a.extra_min,minimum_high_parent=a.low,
            rare_edges=a.rare,imported_edges=a.arm,record=a.record,
            counts=dict(zip(("rare_rooted","imported_rooted","pairs","radial","coordinate","partial_assignments","placements","core_shapes","resets","free_visits","winner"),counts)),
            known=old,new=new,examples=examples))
        print(counts,old,new,flush=True)
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("out");p.add_argument("bank");p.add_argument("rare",type=int);p.add_argument("arm",type=int)
    p.add_argument("--record",type=int,default=187);p.add_argument("--low",type=int,default=0)
    p.add_argument("--scaffolds",action="store_true")
    p.add_argument("--complete-short",action="store_true")
    p.add_argument("--tips",action="store_true");p.add_argument("--extra",nargs="*",default=[])
    p.add_argument("--extra-min",type=int,default=184)
    main(p.parse_args())
