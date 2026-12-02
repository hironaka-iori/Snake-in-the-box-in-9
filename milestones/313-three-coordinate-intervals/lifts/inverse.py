"""Recover every possible donor of Carlson's 98-edge path for this construction."""
from collections import Counter
from six import HERE,M,inputs,key,checked,save,lifted
from scan import load

def single_edits(q,n):
    yield -1,q
    for i,v in enumerate(q):
        if i==0 or i==len(q)-1:
            near=q[1] if i==0 else q[-2]
            targets=[near^(1<<axis) for axis in range(n) if near^(1<<axis)!=v]
        else:targets=[q[i-1]^v^q[i+1]]
        for new in targets:yield i,q[:i]+[new]+q[i+1:]

def induced(q,n):
    chosen=set()
    for i,v in enumerate(q):
        if v in chosen:return False
        contacts=[v^(1<<a) for a in range(n) if v^(1<<a) in chosen]
        if contacts!=([] if i==0 else [q[i-1]]):return False
        chosen.add(v)
    return True

def main():
    q=load(M/"276-partners-of-optimal-arms/input-arms.json")["published"]["Carlson"]["geometric_vertices"]
    checked(q,8);assert len(q)==99
    windows={key(p[i:i+93]) for p in inputs("eight96")[1] for i in range(5)}
    candidates=valid=interior=0;seen={};lengths=Counter();replacements=Counter()
    for edit,walk in single_edits(q,8):
        triples={}
        for i in range(len(walk)-3):
            route=tuple(v^u for v,u in zip(walk[i:i+3],walk[i+1:i+4]))
            if len(set(route))==3:triples.setdefault(sum(route),[]).append((i,route))
        for mask,pairs in triples.items():
            for i,left in pairs:
                for t,rr in pairs:
                    if t<i+3:continue
                    candidates+=1
                    donor=walk[:i]+[v^mask for v in walk[i+3:t+1]]+walk[t+4:]
                    if not induced(donor,8):continue
                    j=t-3;right=rr[::-1];assert lifted(donor,i,j,mask,left,right)==walk
                    valid+=1;lengths[j-i]+=1;replacements[edit>=0]+=1
                    strictly=0<i<=j<len(donor)-1
                    interior+=strictly
                    k=key(donor);example=dict(source_vertices=donor,translation=mask,interval=[i,j],left=left,right=right,
                            target_edit=edit,strictly_internal=strictly,archived_window=k in windows)
                    if k not in seen or strictly and not seen[k]["strictly_internal"]:seen[k]=example
    report=dict(target=q,intermediate_walks=1+97+14,candidate_pairs=candidates,
                valid_placements=valid,internal_placements=interior,distinct_donor_shapes=len(seen),
                shapes_outside_archived_windows=sum(not r["archived_window"] for r in seen.values()),
                interval_lengths=dict(sorted(lengths.items())),pristine_and_corrected=list((replacements[False],replacements[True])),
                donors=list(seen.values()))
    save(HERE/"inverse-eight.json",report)
    print({k:v for k,v in report.items() if k not in ("target","donors")},flush=True)

if __name__=="__main__":main()
