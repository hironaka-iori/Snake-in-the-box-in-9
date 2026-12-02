"""Check four endpoint additions, singly feasible arms and the published coil."""
from collections import Counter, defaultdict
import gzip
import json

from recuts import EARLIER, HERE, ROUND, census, check_path, closure, facet_index, fields, filehash, projected, read, save

N = [tuple(v^(1<<j) for j in range(9)) for v in range(512)]


def tails(q,tip):
    # Grow the chosen end in isolation. Occupied-neighbour counts are updated
    # locally, including around vertices that have already been chosen.
    occupied=set(q)
    counts=[0]*512
    for v in q:
        for w in N[v]: counts[w]+=1
    levels=[[()]]+[[] for _ in range(4)]
    def visit(tip,tail):
        if len(tail)==4: return
        for v in N[tip]:
            if v in occupied or counts[v]!=1: continue
            following=tail+(v,)
            levels[len(following)].append(following)
            occupied.add(v)
            for w in N[v]: counts[w]+=1
            visit(v,following)
            for w in N[v]: counts[w]-=1
            occupied.remove(v)
    visit(tip,())
    return levels


def cycle_check(c):
    assert len(set(c))==len(c)==192
    occupied=set(c)
    for i,v in enumerate(c):
        assert occupied.intersection(N[v])=={c[i-1],c[(i+1)%192]}


def main():
    parent_file=HERE/"exact-188.jsonl.gz";parent_audit=read(HERE/"parents-188.json")
    assert filehash(parent_file)==parent_audit["parents_sha256"]
    coil_file=ROUND.parent/"243-coil-opening/coil9.json"
    coil,=read(coil_file)["q9_rows"]; coil=coil["vertices"][:192]
    cycle_check(coil)
    arcs,cycles=defaultdict(list),defaultdict(list)
    for j in range(192):
        seq=(coil+coil)[j:j+192]
        arcs[census.normal(seq[:189])].append(j)
        cycles[census.normal(seq)].append(j)
    reference=read(EARLIER/"closure-census-7.json")
    known={r["normal_word"]:r["path"] for r in reference["witnesses"]}
    del reference
    positives={};parents=set();residual={};conflicts=Counter();maxima=Counter()
    pattern_hist=Counter();tips_hist=Counter();incidents=0;allocations=Counter()
    with gzip.open(parent_file,"rb") as f:
        for line in f:
            row=json.loads(line);q=row["path"];word=census.normal(q)
            assert len(q)==189 and word==row["normal_word"] and word not in parents
            parents.add(word)
            left=tails(q,q[0]);right=tails(q,q[-1])
            tips_hist[tuple(sorted((len(left[1]),len(right[1]))))]+=1
            nr=len(left[2])*len(right[2])
            pattern_hist[nr]+=1
            if nr:
                starts=arcs[word]
                assert starts
                arc=(coil+coil)[starts[0]:starts[0]+189]
                maps=[dict(start=starts[0],map=census.identifying_map(q,arc))]
                shared_sites=set();all_wraps=set()
                for a,b in left[2]:
                    for c,d in right[2]:
                        exact=[(u,v) for u in (a,b) for v in (c,d) if (u^v).bit_count()==1]
                        if b==d:
                            assert set(exact)=={(a,d),(b,c)}
                            conflicts["same second site"]+=1
                            ring=[a,*q,c,b]; cycle_check(ring)
                            matching=cycles[census.normal(ring)]
                            assert matching
                            k=matching[0]
                            coord=census.identifying_map(ring,(coil+coil)[k:k+192])
                            maps.append(dict(left=[a,b],right=[c,d],rotation=k,cycle_map=coord))
                            shared_sites.add((a,c,b));all_wraps.add((a,c,b))
                            incidents+=1
                        else:
                            assert len(exact)==1 and exact[0] in ((a,d),(b,c))
                            conflicts["one extra adjacency"]+=1
                            all_wraps.add((a,c,d if exact[0]==(a,d) else b))
                            maps.append(dict(left=[a,b],right=[c,d],cross_edge=list(exact[0])))
                assert shared_sites==all_wraps
                residual[word]=maps
            top=188
            for i in range(5):
                for j in range(5-i):
                    if i+j==0: continue
                    for a in left[i]:
                        for b in right[j]:
                            if any((x^y).bit_count()<=1 for x in a for y in b): continue
                            path=list(a[::-1])+q+list(b)
                            length=len(path)-1
                            top=max(top,length)
                            allocations[i,j]+=1
                            w=census.normal(path)
                            if w in positives: continue
                            check_path(path)
                            r=dict(parent=word,left=a,right=b)
                            if w in known:
                                r["closed_to_path"]=census.identifying_map(known[w],path)
                            else:
                                r["path"]=path
                            positives[w]=r
            maxima[top]+=1
    assert len(parents)==parent_audit["distinct_shapes"]["188"] and set(residual)==set(arcs)
    reached=Counter(map(len,positives));outside=Counter(len(w) for w in positives.keys()-known.keys())
    assert reached.get(192,0)==0
    bank_file=ROUND.parents[1]/"work/bank9.json"
    donors=[r["vertex_sequence"] for r in read(bank_file)]
    all191={census.normal(q):i for i,q in enumerate(donors)}
    assert len(all191)==len(donors)==131
    missing={i for w,i in all191.items() if w not in positives}
    windows={}
    for i,q in enumerate(donors):
        available=[j for j in range(4) if census.normal(q[j:j+189]) in parents]
        assert bool(available)==(i not in missing)
        windows[i]=available
    points,_,_=closure.snapshot(7)
    classify=facet_index(points)
    def cuts(q):
        result=[]
        for a in range(9):
            pair=[]
            for side in (0,1):
                try:
                    fac,offset,axes=classify(bytes(sorted(projected(q,a,side))))
                    pair.append([fac,offset,axes])
                except ValueError:
                    pair.append(None)
            result.append(pair)
        return result
    exclusion={}
    for i in sorted(missing):
        q=donors[i]
        whole=cuts(q); split=[cuts(q[j:j+189]) for j in range(4)]
        assert all(all(v is not None for v in p) for p in whole)
        assert all(None in pair for row in split for pair in row)
        exclusion[i]=dict(whole=whole,windows=split)
    primary=read(ROUND/"tips/joins.json");geometry=read(ROUND/"tips/geometry.json")
    assert {int(k):v for k,v in primary["maxima_through_four_additions"].items()}==maxima
    assert {int(k):v for k,v in primary["reached_shapes"].items()}==reached
    assert {int(k):v for k,v in primary["outside_reference_shapes"].items()}==outside
    assert {f"{a},{b}":n for (a,b),n in tips_hist.items()}==primary["tip_counts"]
    assert {f"{k},0":v for k,v in pattern_hist.items()}==primary["prospective_and_compatible_pair_histogram"]
    assert geometry["source_coil_sha256"]==filehash(coil_file) and geometry["arm_conflicts"]==conflicts
    assert len(residual)==geometry["residual_cores"]==geometry["published_coil_distinct_188_arcs"]
    assert incidents==geometry["incidents_isometric_to_published"]==geometry["induced_coil_incidents"]
    assert {str(i):js for i,js in windows.items()}==geometry["recognised_188_windows_by_191"]
    assert missing=={127,128} and set(geometry["missing_191"])=={"127","128"}
    for i,n in exclusion.items():
        saved=geometry["missing_191"][str(i)]
        def facs(pairs):
            return [[None if v is None else v[0] for v in pair] for pair in pairs]
        assert facs(n["whole"])==saved["whole"] and [facs(a) for a in n["windows"]]==saved["window_splits"]
    hashes={f.name:filehash(f) for f in (parent_file,coil_file,bank_file,ROUND/"tips/joins.json",ROUND/"tips/geometry.json")}
    returned=None
    second=ROUND/"level-2.json.gz"
    if second.exists():
        returned_words={census.normal(r["path"]) for k,r in fields(second) if k=="paths"}
        outside_words=positives.keys()-known.keys()
        returned=dict(endpoint_only=len(outside_words-returned_words),both=len(outside_words&returned_words),
                      facet_return_only=len(returned_words-outside_words))
        hashes[second.name]=filehash(second)
    save(HERE/"tip-coils.json",dict(inputs=hashes,parents=len(parents),reached=dict(reached),outside=dict(outside),
         parent_maxima=dict(maxima),two_arm_cores=len(residual),coil_arcs=len(arcs),coil_incidents=incidents,
         arm_conflicts=dict(conflicts),prospective_pair_histogram=dict(pattern_hist),allocations={f"{i},{j}":v for (i,j),v in allocations.items()},
         coil_certificates=residual,missing_191=exclusion,recognised_windows=windows,extension_witnesses=positives,
         outside_extensions_compared_with_second_round_joins=returned))
    print(len(parents),"parents;",dict(reached),"reached;",dict(outside),"outside;",len(residual),"coil arcs;",
          dict(conflicts),"conflicts; missing 191",sorted(missing),flush=True)


if __name__=="__main__":
    main()
