"""Replace one vertex of an archived arm, then try every archived partner."""
import argparse
from collections import Counter
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from arms import HERE, ROUND, arms, normal, vertices, old


def mutations(archive):
    neighbours=[{v^(1<<j) for j in range(9)} for v in range(512)]
    changed={}
    for word in archive:
        path=vertices(word)
        occupied=set(path)
        for i,u in enumerate(path):
            adjacent=set(path[max(0,i-1):i])|set(path[i+1:i+2])
            for v in neighbours[next(iter(adjacent))]-occupied:
                if neighbours[v]&occupied!=adjacent:continue
                q=path.copy();q[i]=v
                shape=normal(q)
                if shape not in archive:changed.setdefault(shape,(word,i,v))
    return changed


def run(a):
    archive=arms("records",0,96)
    changed=mutations(archive)
    words=list(changed)
    if a.mode=="centre":words=[w for w in words if changed[w][1]==0]
    elif a.mode=="tip":words=[w for w in words if changed[w][1]==96]
    base=list(archive)
    end=min(a.stop or len(words),len(words)); total=nodes=0
    paired=a.mode=="both"
    partners=words if paired else base
    outcome=dict(original=len(base),mutants=len(changed),mode=a.mode,subset=len(words),start=a.start,end=end,
                 first_source_site=dict(Counter(changed[w][1] for w in words)))
    with TemporaryDirectory() as tmp:
        folder=Path(tmp);exe=folder/"arms.exe";src=folder/"input"
        subprocess.run([old.CSC,"/nologo","/optimize+",f"/out:{exe}",HERE/"Join.cs"],check=True)
        for first in range(a.start,end,4000):
          extra=words[first:min(first+4000,end)]
          for partner in range(first if paired else 0,len(partners),4000):
            right=partners[partner:partner+4000]
            diagonal=paired and partner==first and len(right)==len(extra)
            batch=extra if diagonal else extra+right
            with src.open("w",encoding="ascii") as f:
                for word in batch:print(",".join(map(str,vertices(word))),file=f)
            j0=0 if diagonal else len(extra)
            result=subprocess.check_output(list(map(str,[exe,src,0,len(extra),j0,j0+len(right),"symmetric" if diagonal else "all"])),text=True)
            for line in result.splitlines():
                t=line.split()
                if t[0]=="PATH":
                    i,j=map(int,t[1:3]);p=list(map(int,t[4].split(",")));old.valid(p,9)
                    axes=list(map(int,t[3].split(",")));word=extra[i];other=right[j-j0]
                    assert len(set(axes))==len(axes) and all(0<=x<9 for x in axes)
                    assert p==vertices(word)[::-1]+vertices([axes[x] for x in other])[1:] and len(p)==193
                    original,index,site=changed[word]
                    outcome.update(witness=p,axes=axes,first_source=archive[original],replaced_index=index,
                                   inserted_site_in_normalised_donor=site)
                    if paired:
                        other_original,other_index,other_site=changed[other]
                        outcome.update(second_source=archive[other_original],second_replaced_index=other_index,
                                       second_inserted_site=other_site)
                    else:outcome["second_source"]=archive[other]
                    old.save(ROUND/"longer-snake.json",outcome)
                else:
                    assert t[0] in ("DONE","STOP")
                    total+=int(t[1]);nodes+=int(t[2])
            if "witness" in outcome:break
          if "witness" in outcome:break
    expected=sum(len(partners)-i for i in range(a.start,end)) if paired else (end-a.start)*len(base)
    outcome.update(pairs=total,partial_permutations=nodes,exhausted=total==expected)
    old.save(HERE/f"changed-{a.mode}-{a.start}-{end}.json",outcome)
    print({k:v for k,v in outcome.items() if k not in ("first_source_site","witness")})


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("mode",choices=["all","centre","tip","both"])
    p.add_argument("--start",type=int,default=0);p.add_argument("--stop",type=int)
    args=p.parse_args()
    if args.mode=="both" and (args.start or args.stop):p.error("The symmetric census uses the full range.")
    run(args)
