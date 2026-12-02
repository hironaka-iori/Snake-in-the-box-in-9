"""Verify every return generation against the final independent crossing census."""
import argparse
from array import array
from collections import Counter

from recuts import EARLIER, HERE, ROUND, census, check_path, closure, facet_index, fields, filehash, permute, projected, read, save


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--level",type=int,required=True)
    last=p.parse_args().level
    points,_,_=closure.snapshot(7)
    initial=len(points)
    first_file=ROUND/"level-1.json.gz"
    verified_file=HERE/"level-1-geometry.json"
    verified=read(verified_file)
    assert verified["inputs"][first_file.name]==filehash(first_file)
    assert verified["input_facets"]==initial and verified["level"]==1
    for k,r in fields(first_file):
        if k=="facets":points.append(bytes(r["points"]))
    assert len(points)==verified["distinct_expanded_facets"]
    report=HERE/f"return-census-{last}-189-from-{initial}.json"
    complete=read(report)
    expected={r["normal_word"]:r for r in complete["paths"]}
    assert len(expected)==sum(complete["new_by_length"].values())
    born=[0]*initial+[1]*(len(points)-initial)
    first=initial;source_maps=[];parents={};levels=[]
    for level in range(2,last+1):
        stage=ROUND/f"level-{level}.json.gz"
        assert filehash(stage)==complete["primary_stages"]["level_sha256"][str(level)]
        size=len(points);stamp=closure.fingerprint(points);meta={}
        added=[];source_refs=[]
        for k,r in fields(stage):
            if k=="paths":
                q=r["path"];a,b=r["first"],r["second"];pm,offset=r["axes"],r["shift"]
                assert 0<=min(a,b) and first<=max(a,b)<size
                assert sorted(pm)==list(range(8)) and 0<=offset<256
                assert set(q)=={permute(v,pm)^offset for v in points[a]}|{256+v for v in points[b]}
                check_path(q)
                w=census.normal(q);independent=expected[w]
                assert w not in parents and independent["primary"]==[level,len(added)]
                assert census.identifying_map(q,independent["path"])==independent["primary_to_independent"]
                parents[w]=(level,array("H",q));added.append(w)
            elif k=="facets":
                index=len(points)
                i,a,s=r["source"]
                assert 0<=i<len(added) and 0<=a<9 and s in (0,1)
                source_refs.append((index,added[i],a,s))
                points.append(bytes(r["points"]));born.append(level)
            else:
                meta[k]=r
        assert meta["input_hash"]==stamp and meta["complete"] and meta["first_new"]==first
        assert meta["input_size"]==size and meta["new_facets"]==len(source_refs)
        if level==last:
            assert complete["inputs"]["facets"]==stamp
        levels.append([level,len(added),len(source_refs)])
        source_maps.extend(source_refs);first=size
    assert set(parents)==set(expected)
    identify=facet_index(points);first_occurrence={};incidence={}
    for w,(level,q) in parents.items():
        ids=[identify(bytes(sorted(projected(q,a,s))))[0] for a in range(9) for s in (0,1)]
        assert level==1+min(max(born[a],born[b]) for a,b in zip(ids[::2],ids[1::2]))
        for j in ids:
            if born[j]>=2:
                first_occurrence[j]=min(level,first_occurrence.get(j,level))
        incidence[w]=ids
    assert first_occurrence=={i:n for i,n in enumerate(born) if n>=2}
    maps=[]
    for idx,w,a,s in source_maps:
        j,offset,axes=identify(bytes(sorted(projected(parents[w][1],a,s))))
        assert idx==j and incidence[w][2*a+s]==j
        maps.append([idx,offset,axes])
    endpoints_file=HERE/"tip-coils.json"
    endpoints={w for w,r in read(endpoints_file)["extension_witnesses"].items() if "path" in r}
    endpoint_births=Counter(parents[w][0] for w in endpoints&parents.keys())
    save(HERE/f"return-ancestry-{last}.json",dict(independent=report.name,census_sha256=filehash(report),
         first_level_geometry_sha256=filehash(verified_file),levels=levels,most_recent_input=complete["input_size"],
         final_facets=len(points),new_paths_by_edges=dict(Counter(map(len,parents))),labelled_recuts=18*len(parents),
         fixed_point=(levels[-1][2]==0),recuts=incidence,facet_source_maps=maps,endpoint_sha256=filehash(endpoints_file),
         outside_endpoint_shapes_reached_by_level=dict(endpoint_births),endpoint_shapes_still_outside=sorted(endpoints-parents.keys())))
    print(levels,"last input",complete["input_size"],"final facets",len(points),"labelled recuts",18*len(parents),flush=True)


if __name__=="__main__":
    main()
