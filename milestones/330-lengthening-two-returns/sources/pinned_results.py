"""Count the contributor's pinned public records and verify the window-job coverage."""
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import re
from tempfile import gettempdir
from urllib.request import urlopen


HERE=Path(__file__).resolve().parent
BASE="61ecdf4815da2c4c65a5fb2cf879241851b7d140"
REV="939c19f7344eb09975430886ab5989fd0a2bf4bc"
CACHE=Path(gettempdir())/"snake-round330-pinned-read"
DIGESTS={}
METHODS="milestones/42-new-methods/"


def retrieve(path, revision=REV):
    where=CACHE/revision/path
    if not where.exists():
        where.parent.mkdir(parents=True,exist_ok=True)
        url=f"https://raw.githubusercontent.com/hironaka-iori/Snake-in-the-box-in-9/{revision}/{path}"
        where.write_bytes(urlopen(url,timeout=40).read())
    data=where.read_bytes()
    DIGESTS[f"{revision[:8]}/{path}"]=sha256(data).hexdigest()
    return data.decode().splitlines()


def shadow(revision):
    rows=retrieve(METHODS+"B/logs/shadow_192_4.txt",revision)
    tags={r.split()[0]:r.split()[3] for r in rows}
    assert len(rows)==len(tags)
    return tags


def windows(seeds,width,lengths,path):
    expected=set()
    for l in seeds:
        _,name,*raw=l.split()
        vertices=list(map(int,raw))
        transitions=[(a^b).bit_length()-1 for a,b in zip(vertices,vertices[1:])]
        counts=Counter(transitions)
        light=sorted(range(9),key=lambda x:(counts[x],x))[:3]
        moves=[a for a in transitions if a in light]
        lab={a:i for i,a in enumerate(dict.fromkeys(moves+light))}
        words=[tuple(map(lab.get,moves[i:i+width-1])) for i in range(len(moves)-width+2)]
        for i,w in enumerate(words):
            target=0
            for a in w: target^=1<<a
            for m in lengths:
                for change in product(range(3),repeat=m):
                    state=0
                    for a in change: state^=1<<a
                    if state==target:
                        expected.add(f"{name}:{i}:{width}:"+"".join(map(str,change)))
    rows=retrieve(METHODS+path)
    observed={}
    for line in rows:
        fields=line.split()
        assert fields[0]=="INST" and fields[1] in expected and fields[1] not in observed
        if fields[3]=="DONE":
            assert " sols=0 DONE FIX " in line and " V=193 " in line
        else:
            assert fields[3]=="TIMEOUT"
        observed[fields[1]]=fields[3]
    return dict(expected=len(expected),logged=len(rows),status=dict(Counter(observed.values())),
                unlogged=len(expected-observed.keys()))


def main():
    then,now=shadow(BASE),shadow(REV)
    report=dict(base_revision=BASE,reviewed_revision=REV)
    report["radius_four"]=dict(old=dict(Counter(then.values())),current=dict(Counter(now.values())),
        newly_infeasible=len({k for k,v in now.items() if v=="UNSAT"}-{k for k,v in then.items() if v=="UNSAT"}))
    summaries=retrieve(METHODS+"E/logs/shard/bank_100_split_reported.txt")
    ids=[int(re.match(r"idx=(\d+) max=191",s).group(1)) for s in summaries if s.startswith("idx=")]
    direct=retrieve(METHODS+"E/logs/shard/bank_100_split.log")
    assert len(direct)==1 and direct[0].startswith("idx=0 max=191 ")
    report["reported_100_edge_prefix_indices"]=ids
    seeds=retrieve(METHODS+"H/q6q3_seeds.txt")
    report["track_H_seeds"]=dict(Counter(len(s.split())-3 for s in seeds))
    report["H_four_windows"]=windows(seeds,4,[1,3,5],"H/logs/lns2_W4_V193.txt")
    report["H_five_windows"]=windows(seeds,5,[2,4,6],"H/logs/snap/lns2_W5_V193.txt")
    small=retrieve(METHODS+"G/logs/enum_L1-14_V193.txt")
    assert all(f"L={i} V=193" in l and "words=0" in l for i,l in enumerate(small,1)) and len(small)==14
    partial=retrieve(METHODS+"G/logs/enum_L15_V193_s0of1.txt")
    report["G_15_one_shard"]=dict(Counter(l.split()[0] for l in partial if l.startswith(("UNSAT","TIMEOUT","HAM"))))
    faces=retrieve(METHODS+"B/logs/face_192.txt")
    selectors={"18:8:1","41:6:1","79:6:1","100:6:1"}
    report["fixed_100_site_facets"]=[l for l in faces if l.split()[0] in selectors]
    assert len(report["fixed_100_site_facets"])==4 and all(" UNSAT " in l for l in report["fixed_100_site_facets"])
    for path in ("UpperBound230_435.lean","final-audit.txt"):
        retrieve("milestones/37-230-feasibility/audit230/"+path)
    report["sha256"]=DIGESTS
    (HERE/"pinned-results.json").write_text(json.dumps(report,indent=2)+"\n",encoding="ascii",newline="\n")
    print(report["H_four_windows"],report["H_five_windows"],report["G_15_one_shard"])


if __name__=="__main__":
    main()
