"""Assemble both censuses and verify the shorter-donor construction in Q8."""
import json,sys
from collections import Counter
from pathlib import Path

HERE=Path(__file__).resolve().parent
PREV=HERE.parent/"297-bridge-48"
sys.path.insert(0,str(PREV))
from patch_audit import bank,valid


def read(p):return json.loads(p.read_bytes())


def word(q):
    labels={}
    return tuple(labels.setdefault(a^b,len(labels)) for a,b in zip(q,q[1:]))


def shape(q):return min(word(q),word(q[::-1]))


def main():
    archive=bank("archive")
    corpus=read(HERE/"join_audit/extended-corpus-audit.json")
    assert (corpus["labelled"],corpus["distinct"],corpus["donors"])==(21114,8278,1173)
    root=HERE/"join"
    name_by_shape={shape(q):k for k,(_,q) in archive.items()}
    result={}
    census=read(HERE/"join_audit/extended-census-190-0-8278.json")
    report=census["summary"]
    c190=read(root/"extended-190-harvest64.json")
    assert c190["complete"] and c190["fully_covered_indices"]==8278 and not c190["distinct_snakes"]
    totals=[0,0,0]
    indices=set()
    for lo,hi,complete in c190["ranges"]:
        r=read(root/f"extended-190-harvest64-{lo}-{hi}.json")
        assert complete and r["complete"] and (r["first"],r["last_exclusive"])==(lo,hi)
        assert not (indices&set(range(lo,hi)));indices.update(range(lo,hi))
        totals=[a+b for a,b in zip(totals,r["partitions"][-1][-3:])]
    assert indices==set(range(8278))
    assert totals==[report[k] for k in ("matched_footprints","exact_contacts","solutions")]
    assert report["inequivalent"]==len(census["witnesses"])==len(census["source_shape_sha256_to_labels"])==1173
    assert len({shape(v["path"]) for v in census["witnesses"]})==1173
    assert Counter(len(v["path"])-1 for v in census["witnesses"])=={190:1042,191:131}
    result[190]=dict(footprint_alignments=totals[0],exact_intersections=totals[1],induced_paths=totals[2],
                     shape_pairs=report["successful_pairs"],length190_shapes=1042,length191_shapes=131)
    for target,f1,f2 in [(192,"extended-192-near3.json","extended-192-0-8278.json"),
                         (191,"extended-191-census.json","extended-census-191-0-8278.json")]:
        one=read(root/f1);two=read(HERE/"join_audit"/f2)
        report=two.get("summary",two);report=report.get("summary",report)
        assert one["complete"] and one["target"]==report["threshold"]==target
        counts=one["partitions"][-1][-3:]
        assert counts==[report["matched_footprints"],report["exact_contacts"],report["solutions"]]
        if target==191:
            matched=set()
            for r in one["distinct_snakes"]:
                q=r["path"];valid(q,9);assert len(q)==192
                matched.add(name_by_shape[shape(q)])
            assert len(one["distinct_snakes"])==len(matched)==131 and matched==set(archive)
            independent={name_by_shape[shape(r["path"])] for r in two["witnesses"]}
            assert matched==independent and sum(r["count"] for r in two["witnesses"])==counts[-1]
        else:assert counts[-1]==0 and one.get("witness") is None
        result[target]=dict(footprint_alignments=counts[0],exact_intersections=counts[1],
                            induced_paths=counts[2],shape_pairs=report["successful_pairs"])
    controls=bank("controls");q=controls["q8-98"][1]
    donors=[shape(controls[k][1]) for k in ["q8-15","q8-17"]]
    windows=[q[:-2],q[2:]]
    assert set(map(shape,windows))==set(donors)
    splits=[]
    for a in range(8):
        for s in (0,1):
            p0=[v for v in windows[0] if v>>a&1==s]
            p1=[v for v in windows[1] if v>>a&1!=s]
            if set(p0+p1)==set(q):
                splits.append(dict(axis=a,initial_window_side=s,final_window_side=1-s))
    assert [r["axis"] for r in splits]==[1,2,6]
    groups=read(PREV/"faces-archive.json")
    old={int(k.split("-")[0]) for k,r in read(PREV/"face-archive-audit.json")["decisions"].items() if r["status"]=="excluded"}
    old|=set(map(int,read(PREV/"face-transfers-audit.json")["classes"]))
    new=set(map(int,read(HERE/"facets-audit.json")))
    endpoint=read(HERE/"endpoint/archive-192-audit.json")
    assert endpoint["statuses"]["excluded"]==10
    new.update(int(r["id"]) for r in map(json.loads,(HERE/"endpoint/archive-192.jsonl").read_bytes().splitlines()) if r["status"]=="excluded")
    result["unrestricted_fixed_facets"]=dict(new_classes=len(new-old),new_labelled=sum(len(groups[i]) for i in new-old),
            closed_classes=len(new|old),closed_labelled=sum(len(groups[i]) for i in new|old))
    result["q8_control"]=dict(initial_donor=["q8-15","q8-17"][donors.index(shape(windows[0]))],
        final_donor=["q8-15","q8-17"][donors.index(shape(windows[1]))],splits=splits,path=q)
    descent=read(root/"descent-witness.json");w=descent["witness"]
    valid(w["path"],9)
    assert len(w["path"])==190 and w["new_facets"] and descent["archive_classes"]==8278
    second=read(root/"descent-192-near2.json")
    assert second["complete"] and second["partitions"][-1][-2:]==[0,0]
    result["sharp_escape"]=dict(maximum_edges=189,first_class=w["first_class"],second_class=w["second_class"],
        sample_index=w["sample_index"],exhibited_new_facet=w["new_facets"][0],
        new_classes=len(read(root/"descent.json")["new_classes"]),second_stage_footprint_alignments=second["partitions"][-1][-3])
    (HERE/"conclusions.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf8")
    print(result[191],result[192],result["unrestricted_fixed_facets"],splits)


if __name__=="__main__":main()
