"""Recognise every two-connector inverse of one target at a specified length."""
from collections import defaultdict
import json
import sys
from controls import HERE, catalogue, verify_path, key


def inverse_words(path, gap):
    """Yield exact canonical donor shapes, even if the unjoined path has a chord."""
    n = len(path)-1
    if gap%2 or gap<4:return
    for first_len in range(2,gap-1):
        second_len=gap-first_len
        by_delta=defaultdict(list)
        for u in range(n-second_len+1):
            by_delta[path[u]^path[u+second_len]].append(u)
        for s in range(n-first_len+1):
            t=s+first_len
            delta=path[s]^path[t]
            if delta.bit_count()<2:continue
            for u in by_delta[delta]:
                if u<t+2:continue
                v=u+second_len
                d=path[:s]+[x^delta for x in path[t:u+1]]+path[v+1:]
                yield key(d)


def check(w,q,dim):
    d=w["donor"];i,j=w["interval"];h=w["release"];m=w["mask"]
    s,t,u,v=w["target_ports"];z,e=w["target_gap"]
    a=d[:i+1]; b=[x^m for x in d[i:j+1]];c=d[j:]
    if h<i:
        a=a[:h]+q[z+1:e]+a[h+1:]
    else:
        h2=h-j
        c=c[:h2]+q[z+1:e]+c[h2+1:]
    reassembled=a+q[s+1:t]+b+q[u+1:v]+c
    assert reassembled==q
    verify_path(d,dim);verify_path(reassembled,dim)
    obstructions=[k for k in range(i,j+1) if (d[h]^d[k]^m).bit_count()<=1]
    assert obstructions==w["obstructed_indices"] and obstructions


def main(files):
    for f in files:
        p=HERE/f
        bank=p.name.split('-')[0]
        dim,targets,_=catalogue(bank)
        raw=json.loads(p.read_bytes())
        checks=[]
        for desc,w in raw["examples"].items():
            q=targets[w["record"]]
            check(w,q,dim)
            gap=len(q)-len(w["donor"])
            dkey=key(w["donor"]); possible=matching=0
            for shape in inverse_words(q,gap):
                possible+=1
                matching+=shape==dkey
            checks.append(dict(example=desc,target=w["record"],donor_edges=len(w["donor"])-1,
                               target_edges=len(q)-1,all_two_connector_patterns=possible,
                               two_connector_isometric_matches=matching))
        p.with_name('verified-'+p.name).write_text(json.dumps(checks,indent=2)+'\n')
        print(f,checks,flush=True)

if __name__=='__main__':main(sys.argv[1:])
