"""Verify construction records and the completeness counts for a given retained length."""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import runpy
driver=runpy.run_path(str(Path(__file__).with_name("search.py")))
HERE,initial,read,save,bank=(driver[k] for k in ("HERE","initial","read","save","bank"))

def canonical(q):
    def one(seq):
        names={}
        return bytes(names.setdefault(v^w,len(names)) for v,w in zip(seq,seq[1:]))
    return min(one(q),one(q[::-1]))

def valid(q):
    placed=set()
    for i,w in enumerate(q):
        assert w in range(512) and w not in placed
        contacts={w^(1<<s) for s in range(9)}&placed
        assert contacts==({q[i-1]} if i else set())
        placed.add(w)

def main(core):
    folder=HERE/str(core);r=read(folder/"closure.json")
    assert r["closed"] and not r["found192"] and r["core"]==core
    parents,labels=initial();old=set(map(canonical,parents));seen=set(old);high={};depth=[0]*len(parents)
    assert sha256(b"".join(map(canonical,parents))).hexdigest()==r["initial_sha256"]
    archive={canonical(q):label for label,q in bank("all")[2].items()}
    cursor=0;totals=Counter();gens=[];first=None;outside=[]
    for phase,d in enumerate(r["phases"]):
        end=len(parents);assert d["start"]==cursor and d["stop"]==end
        start=len(seen);oldhigh=len(high)
        for name in d["blocks"]:
            block=read(folder/name);assert block["start"]==cursor and block["source_sha256"]==r["source_sha256"]
            assert block["reference_sha256"]==sha256(b"".join(sorted(seen|high.keys()))).hexdigest()
            stop=block["stop"];rows=block["rows"]
            assert len(rows)==stop-cursor and all(z[0]==j and z[1]==(j+1)*84*(190-core) and z[6]==0 for j,z in enumerate(rows))
            for k,n in zip(("charts","distinct_by_batch","colourings","colour_states","tail_visits","capped","cache_resets"),rows[-1][1:8]):totals[k]+=n
            count=Counter()
            for i,item in enumerate(block["added"]):
                q=item["vertices"];valid(q);k=canonical(q);size=len(q)-1;count[size]+=1
                l,t=item["free"];a=item["mask"];j=item["offset"];s=item["source"];p=parents[s]
                assert l>=0 and t>=0 and cursor<=s<stop and a in range(512) and a.bit_count()==3
                assert size==l+t+core and 189<=size<=191 and j in range(190-core)
                assert all((q[l+z]&~a)==(p[j+z]&~a) for z in range(core+1))
                assert depth[s]==phase
                if size>189:
                    assert k not in high;high[k]=archive.get(k)
                for trim in range(size-188):
                    z=q[trim:trim+190];zk=canonical(z)
                    if zk in seen:continue
                    rec=dict(index=len(parents),file=name,row=i,parent=s,trim=trim)
                    outside.append(rec)
                    if first is None:first=rec
                    seen.add(zk);parents.append(z);depth.append(phase+1)
            assert [count[k] for k in range(189,193)]==rows[-1][-1]
            cursor=stop
        assert d["new189"]==len(seen)-start
        gens.append(dict(source_count=end-d["start"],new189=len(seen)-start,new_high=len(high)-oldhigh))
    assert outside==r["new189"] and cursor==len(seen)==r["final189"] and set(high)>=set(archive)
    if first is not None:
        cert=read(folder/"first-exit.json");q=cert["target_vertices"];p=cert["source_vertices"];valid(p);valid(q)
        assert canonical(p) in old and canonical(q[cert["trim"]:cert["trim"]+190]) not in old
        assert parents[first["parent"]]==p and cert["trim"]==first["trim"] and first["parent"]<3752
        assert len(q)==190, "First exit must itself be a 189-edge path for this certificate."
        details=dict(source_index=first["parent"],source_label=labels[first["parent"]],axes=[a for a in range(9) if (1<<a)&cert["mask"]],
                     source_offset=cert["offset"],target_offset=cert["free"][0],source_free=[cert["offset"],189-core-cert["offset"]],target_free=cert["free"])
    else:details=None
    result=dict(core=core,initial189=len(old),final189=len(seen),high190=sum(len(k)==190 for k in high),high191=sum(len(k)==191 for k in high),
                outside_high_archive=sum(a is None for a in high.values()),all_1173_known_attained=set(archive)<=set(high),
                searched=cursor,depth_counts=dict(Counter(depth)),generations=gens,totals=dict(totals),first_verified_exit=details)
    save(folder/"verification.json",result);print(result,flush=True)
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("core",type=int);main(p.parse_args().core)
