"""Collect the split decisions and verify the provenance of every reported positive join."""
from hashlib import sha256
from cuts import HERE, old, name, vertices, save


def word(path):
    return bytes((a^b).bit_length()-1 for a,b in zip(path,path[1:]))


def shape(path):
    w=word(path)
    return min(name(w),name(w[::-1]))


def main():
    donors={r["donor_index"]:r["path"] for r in old.read(HERE.parent/"248-rooted-arm-capacity/parents.json")["rows"] if r["edges"]==96}
    record=old.read(HERE.parent/"298-facet-reconstruction/conclusions.json")["q8_control"]["path"]
    windows={shape(record[i:i+97]) for i in range(3)}
    assert sorted(i for i,q in donors.items() if shape(q) in windows)==[15,16,17]
    summary={}
    for group in ("records","q8-other","q8","q8-other97"):
        folder=HERE/("cuts-"+group)
        if not folder.is_dir():continue
        rows=[old.read(f) for f in sorted(folder.glob("*.json"))]
        first,end=(39,96) if group=="records" else ((1,48) if group=="q8-other97" else (2,49))
        assert [r["short"] for r in rows]==list(range(first,end+1))
        positives=[];images={}
        for row in rows:
            if "path" not in row:assert row["exhaustive"];continue
            q=row["path"];old.valid(q,row["dimension"]);cut=row["short"]
            assert row["dimension"]==8 and len(q)==cut+row["long"]+1
            seg=[]
            for length,src in ((cut,row["short_donor"]),(row["long"],row["long_donor"])):
                i,start,rev=src;arm=donors[i][start:start+length+1]
                if rev:arm.reverse()
                seg.append(name(word(arm)))
            assert q==vertices(seg[0])[::-1]+vertices([row["axes"][j] for j in seg[1]])[1:]
            key=shape(q)
            images.setdefault(key,[]).append(cut);positives.append(cut)
        summary[group]=dict(number_of_cuts=len(rows),pairs=sum(r["pairs"] for r in rows),
           partial_permutations=sum(r["permutation_nodes"] for r in rows),positive_cuts=positives,
           visited_image_shapes=len(images),carlson_cuts=images.get(shape(record),[]))
    save(HERE/"conclusions.json",summary)
    for key,data in summary.items():print(key,data["pairs"],len(data["positive_cuts"]),data["visited_image_shapes"],len(data["carlson_cuts"]))


if __name__=="__main__":main()
