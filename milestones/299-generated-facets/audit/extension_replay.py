"""Independently regrow both ends of each reconstructed 189-edge catalogue join."""
from collections import Counter,defaultdict
import csv
from hashlib import sha256
from io import StringIO
from zipfile import ZipFile

from catalogue import HERE,PREV,ROUND,check_path,digest,read,save

NEAR=[sum(1<<(v^(1<<i)) for i in range(9)) for v in range(512)]


def vertices(mask):
    while mask:
        bit=mask&-mask
        yield bit.bit_length()-1
        mask^=bit


def word(q):
    def forward(p):
        lookup={}
        return "".join(str(lookup.setdefault(u^v,len(lookup))) for u,v in zip(p,p[1:]))
    return min(forward(q),forward(q[::-1]))


def mapping(source,target):
    for orientation in (False,True):
        a=source[::-1] if orientation else source
        correspondence={}
        for u,v,x,y in zip(a,a[1:],target,target[1:]):
            first=(u^v).bit_length()-1;second=(x^y).bit_length()-1
            if correspondence.setdefault(first,second)!=second:
                break
        else:
            if len(set(correspondence.values()))!=len(correspondence):continue
            unused=iter(sorted(set(range(9))-set(correspondence.values())))
            perm=[correspondence[i] if i in correspondence else next(unused) for i in range(9)]
            def image(v):
                return sum((1<<j) for i,j in enumerate(perm) if (v>>i)&1)
            xor=image(a[0])^target[0]
            assert [image(v)^xor for v in a]==target
            return [orientation,perm,xor]
    raise ValueError("No verified cube map for an allegedly archived extension")


def reconstruct(row,facets):
    pm=row["axes"];shift=row["xor"]
    assert sorted(pm)==list(range(8)) and 0<=shift<256
    lower=set(facets[row["target_side"]])
    upper={256+(shift^sum(1<<b for i,b in enumerate(pm) if v>>i&1)) for v in facets[row["source_side"]]}
    occ=sum(1<<v for v in lower|upper)
    tips=sorted(v for v in vertices(occ) if (NEAR[v]&occ).bit_count()==1)
    assert len(tips)==2 and occ.bit_count()==190
    q=[tips[0]]
    used=1<<q[0]
    while True:
        fresh=NEAR[q[-1]]&occ&~used
        if not fresh:break
        assert fresh.bit_count()==1
        q.append(fresh.bit_length()-1);used|=fresh
    assert used==occ and q[-1]==tips[1]
    check_path(q)
    assert sha256(word(q).encode("ascii")).hexdigest()==row["shape_sha256"]
    return q,occ


def available(tip,occupied):
    for v in vertices(NEAR[tip]&~occupied):
        if (NEAR[v]&occupied)==(1<<tip):
            yield v


def extensions(q,occupied):
    # For a given completion attach its left tail first, then its right tail.
    # Every intermediate segment is induced, so this fixed order suffices.
    def right(left,added,mask):
        if left or added:
            yield tuple(left),tuple(added)
        if len(left)+len(added)==3:
            return
        tip=added[-1] if added else q[-1]
        for v in available(tip,mask):
            yield from right(left,added+[v],mask|(1<<v))
    def left(added,mask):
        yield from right(added,[],mask)
        if len(added)==3:
            return
        tip=added[-1] if added else q[0]
        for v in available(tip,mask):
            yield from left(added+[v],mask|(1<<v))
    yield from left([],occupied)


def main():
    catalogue=PREV/"join"/"extended.json"
    parents=HERE/"parents-189.json"
    bankfile=PREV.parents[1]/"work"/"bank9.json"
    with ZipFile(bankfile.parent/"record_snakes.csv.zip") as z:
        raw=z.read("snakes_dim9_190.csv")
    archive={f"190-{i}":list(map(int,r["vertices"].split())) for i,r in
             enumerate(csv.DictReader(StringIO(raw.decode("utf8"))))}
    archive.update({f"191-{i}":r["vertex_sequence"] for i,r in enumerate(read(bankfile))})
    known={word(q):name for name,q in archive.items()}
    checks=read(PREV/"join_audit"/"extended-corpus-audit.json")
    assert checks["bank190_csv_sha256"]==sha256(raw).hexdigest() and checks["bank191_sha256"]==digest(bankfile)
    assert len(archive)==len(known)==1173
    windows={}
    for name,q in archive.items():
        for start in range(len(q)-189):
            windows.setdefault(word(q[start:start+190]),[name,start])

    records=read(parents)
    assert records["complete_primary_comparison"] and records["sha256"]["original"]==digest(catalogue)
    facets=[r["points"] for r in read(catalogue)]
    by_length=defaultdict(dict)
    maxima=Counter()
    parent_receipts=[]
    classes=records["classes"]
    assert len(classes)==len({r["shape_sha256"] for r in classes})==912
    for r in classes:
        q,occ=reconstruct(r,facets)
        top=189
        for left,right in extensions(q,occ):
            candidate=list(reversed(left))+q+list(right)
            length=len(candidate)-1
            top=max(top,length)
            w=word(candidate)
            if w in by_length[length]:continue
            check_path(candidate)
            name=known.get(w)
            receipt=dict(parent_shape=r["shape_sha256"],left_nearest_first=left,right_nearest_first=right,
                         archive_name=name)
            if name is not None:
                receipt["archive_to_path"]=mapping(archive[name],candidate)
            else:
                receipt["path"]=candidate
            by_length[length][w]=receipt
        source=windows.get(word(q))
        assert (top>=190)==(source is not None)
        if source is not None:
            name,index=source
            mapping(archive[name][index:index+190],q)
        maxima[top]+=1
        parent_receipts.append([r["shape_sha256"],top,source])

    counts={n:len(by_length[n]) for n in (190,191,192)}
    assert maxima=={189:183,190:541,191:188} and counts=={190:782,191:131,192:0}
    assert all(r["archive_name"] is not None for group in by_length.values() for r in group.values())
    assert {r["archive_name"] for r in by_length[191].values()}=={n for n in archive if n.startswith("191-")}
    inside=sum(item[2] is not None for item in parent_receipts)
    assert inside==729
    primary=read(ROUND/"extensions.json")
    assert {int(n):c for n,c in primary["maximum_through_192"].items()}==maxima
    assert primary["distinct_at_190_191_192"]==list(counts.values()) and primary["parents_inside_archive"]==inside
    result=dict(parents_sha256=digest(parents),catalogue_sha256=digest(catalogue),bank190_csv_sha256=sha256(raw).hexdigest(),
                bank191_sha256=digest(bankfile),parents=len(classes),inside_archive=inside,maxima=dict(maxima),
                distinct_extensions=counts,per_parent=parent_receipts,
                archive_witnesses=[r for n in (190,191) for r in by_length[n].values()])
    save(HERE/"extension-replay.json",result)
    print("maximum counts",dict(sorted(maxima.items())),"extensions",counts,"inside archive",inside,flush=True)


if __name__=="__main__":
    main()
