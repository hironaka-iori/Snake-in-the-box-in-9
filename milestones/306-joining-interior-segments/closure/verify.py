"""Replay reachability independently from literal vertex paths and the saved blocks."""
from collections import Counter
from pathlib import Path
from hashlib import sha256
import sys
import runpy
driver=runpy.run_path(str(Path(__file__).with_name("closure.py")))
HERE,ROUND,read,save,starting=(driver[k] for k in ("HERE","ROUND","read","save","starting"))
sys.path.insert(0,str(ROUND.parent/"305-rebuilding-the-middle/construct"))
from assemble import bank

def word(q):
    def seq(points):
        names={}
        return bytes(names.setdefault(u^v,len(names)) for u,v in zip(points,points[1:]))
    return min(seq(q),seq(q[::-1]))

def valid(q):
    seen=set();adjacent=0
    for i,v in enumerate(q):
        assert 0<=v<512 and v not in seen
        hits=[v^(1<<a) for a in range(9) if (v^(1<<a)) in seen]
        assert hits==([q[i-1]] if i else [])
        adjacent+=len(hits);seen.add(v)
    assert adjacent==len(q)-1

def main():
    report=read(HERE/"closure.json");assert report["closed"] and not report["found192"]
    q0,labels=starting();seeds=read(HERE/"seeds.json.gz")
    assert labels==seeds["labels"] and sha256(b"".join(map(word,q0))).hexdigest()==seeds["sequence_sha256"]
    for q in q0:valid(q)
    donors=list(q0);words={word(q) for q in donors}
    archive={word(q):label for label,q in bank("all")[2].items()}
    high={};depth=[0]*len(donors);pred=[None]*len(donors)
    counts=Counter();stages=[];cursor=0
    for generation,phase in enumerate(report["phases"]):
        end=len(donors);assert cursor==phase["start"] and end==phase["stop"]
        before=len(donors);high_before=len(high)
        for b in phase["blocks"]:
            file=HERE/"blocks"/b["file"];batch=read(file)
            assert batch["source_sha256"]==report["source_sha256"] and batch["start"]==cursor
            stop=batch["stop"];digits=batch["rows"];rows=len(digits)
            assert rows==stop-cursor and all(row[0]==i and row[1]==(i+1)*1848 and row[6]==0 for i,row in enumerate(digits))
            last=digits[-1]
            for k,v in zip(("charts","fresh_charts_within_cache","colourings","colour_states","tail_visits","capped","cache_resets"),last[1:8]):
                counts[k]+=v
            for i,r in enumerate(batch["additions"]):
                q=r["vertices"];valid(q);k=word(q);s=r["source"];a=r["axes"]
                l,t=r["free"];j=r["offset"];p=donors[s]
                assert cursor<=s<stop and j in range(22) and depth[s]==generation and a in range(512) and a.bit_count()==3
                assert len(q)==l+169+t and l>=0 and t>=0 and 190<=len(q)<=192
                assert all(((q[l+z]^p[j+z])&~a)==0 for z in range(169))
                if len(q)>190:
                    assert k not in high;high[k]=archive.get(k)
                for at in range(len(q)-189):
                    piece=q[at:at+190];kk=word(piece)
                    if kk in words:continue
                    words.add(kk);donors.append(piece);depth.append(depth[s]+1)
                    pred.append(dict(source=s,block=b["file"],row=i,trim=at))
            cursor=stop
        stages.append(dict(generation=generation,searched=cursor-phase["start"],new189=len(donors)-before,new_high=len(high)-high_before))
    assert cursor==len(words)==len(donors)==report["searched"] and set(high)==set(archive)
    assert [p["index"] for p in report["new189"]]==list(range(len(q0),len(donors)))
    for r in report["new189"]:
        e=pred[r["index"]];assert all(e[k]==r[k] for k in ("source","block","row")) and e["trim"]==r.get("trim",0)
    previous_file=None
    for h in report["high"]:
        if h["block"]!=previous_file:
            b=read(HERE/"blocks"/h["block"]);previous_file=h["block"]
        q=b["additions"][h["row"]]["vertices"]
        assert archive[word(q)]==h["archive"] and len(q)-1==h["edges"]
    highest=max(depth);far=[i for i,d in enumerate(depth) if d==highest];chains=[]
    for start in far:
        i=start;route=[]
        while pred[i] is not None:
            r=pred[i];route.append(dict(child=i,**r));i=r["source"]
        chains.append(dict(seed=i,seed_source=labels[i],target=start,steps=route[::-1]))
    result=dict(initial=len(q0),final189=len(donors),new189=len(donors)-len(q0),high190=sum(len(k)==190 for k in high),
        high191=sum(len(k)==191 for k in high),outside_high_archive=sum(v is None for v in high.values()),all_1173_attained=True,
        depth_counts=dict(Counter(depth)),furthest_depth=highest,verified_source_and_target_geometry=True,totals=dict(counts),generations=stages,furthest_chains=chains)
    save(HERE/"verification.json",result)
    print({k:v for k,v in result.items() if k!="furthest_chains"},flush=True)
if __name__=="__main__":main()

