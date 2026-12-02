"""Independently glue two overlapping donor words and check the high archive matches literally."""
import csv
from collections import defaultdict
from hashlib import sha256
import io
import json
from pathlib import Path
from zipfile import ZipFile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]


def relabel(word):
    labels=[]
    out=[]
    for x in word:
        if x not in labels:labels.append(x)
        out.append(labels.index(x))
    return tuple(out)


def unoriented(word):
    return min(relabel(word),relabel(word[::-1]))


def key(word):
    return "".join(str(x) for x in word)


def moves(q):
    t=[]
    for x,y in zip(q,q[1:]):
        e=x^y;assert e>0 and e&(e-1)==0
        t.append(e.bit_length()-1)
    return tuple(t)


def literal_path(word,dimension):
    path=[0]
    for axis in word:
        assert 0<=axis<dimension
        path.append(path[-1]^(1<<axis))
    for i,v in enumerate(path):
        for j,u in enumerate(path[:i]):
            d=(v^u).bit_count()
            if not d or (d==1)!=(i-j==1):return None
    return path


def factors(paths,n):
    out={}
    for i,q in enumerate(paths):
        t=moves(q)
        for j in range(len(t)-n+1):
            for reverse,w in enumerate((t[j:j+n],t[j:j+n][::-1])):
                out.setdefault(relabel(w),(i,j,reverse))
    return out


def gaps(short,long,dim):
    # For each shared middle word choose independently its left and right neighbour.
    left=defaultdict(list);right=defaultdict(list)
    for shortword in short:
        left[relabel(shortword[1:])].append(shortword)
        right[relabel(shortword[:-1])].append(shortword)
    found={}
    for middle,lhs in left.items():
        for a in lhs:
            for b in right[middle]:
                mapping=dict(zip(b[:-1],a[1:]))
                assert len(mapping)==len(set(mapping.values()))
                if b[-1] in mapping:
                    choices=[mapping[b[-1]]]
                else:
                    # One new axis for each equality type: the old first axis, when
                    # absent from the middle, or a completely unused coordinate.
                    choices=[]
                    if a[0] not in a[1:]:choices.append(a[0])
                    if max(a)+1<dim:choices.append(max(a)+1)
                for z in choices:
                    candidate=a+(z,)
                    if candidate in long or literal_path(candidate,dim) is None:continue
                    w=key(unoriented(candidate))
                    entry=dict(left=short[a],right=short[b],new_axis=z)
                    found.setdefault(w,entry)
    return found


def main():
    rows=json.loads((ROOT/"work/bank9.json").read_bytes())
    q9=[row["vertex_sequence"] for row in rows]
    sets={k:factors(q9,k) for k in (13,14,15)}
    files={14:HERE/"departures-14.json",15:HERE.parent/"300-recutting-188/arms/departures-15.json"}
    reports={}
    for k,file in files.items():
        prior=json.loads(file.read_bytes())
        wanted=set(prior["words"]) if k==14 else {row["word"] for row in prior["patterns"]}
        actual=gaps(sets[k-1],sets[k],9)
        assert actual.keys()==wanted
        reversible=sorted(w for w in actual if key(relabel(w[::-1]))==w)
        reports[k]=dict(count=len(actual),reference_sha256=sha256(file.read_bytes()).hexdigest(),joins=actual,
                        reversible=reversible)

    full={w for p in (HERE/"q9-k14").glob("*.json") for w in json.loads(p.read_bytes())["high"]}
    matches={}; q190=[]
    with ZipFile(ROOT/"work/record_snakes.csv.zip") as z:
        for row in csv.DictReader(io.StringIO(z.read("snakes_dim9_190.csv").decode())):
            q190.append(list(map(int,row["vertices"].split())))
    for i,q in enumerate(q9+q190):
        t=moves(q)
        assert literal_path(t,9) is not None
        windows=[relabel(t[j:j+14]) for j in range(len(t)-13)]
        if all(w in sets[14] for w in windows):
            w=key(unoriented(t));assert w not in matches
            matches[w]=[len(t),i if i<len(q9) else i-len(q9)]
    assert matches.keys()==full
    q8=json.loads((HERE/"q8-comparison-outside.json").read_bytes())
    targets=q8["targets"];opt=moves(targets["Carlson"]["path"])
    ids=q8["donor_indices"];bank=json.loads((HERE.parent/"248-rooted-arm-capacity/parents.json").read_bytes())["rows"]
    donor={r["donor_index"]:r["path"] for r in bank}
    couple=factors([donor[99],donor[901]],17);all18=factors([donor[i] for i in ids],18)
    assert all(relabel(opt[i:i+17]) in couple for i in range(82))
    missing=[i for i in range(81) if relabel(opt[i:i+18]) not in all18]
    assert missing==[80] and key(relabel(opt[80:]))=="012314251231051324"
    census=json.loads((HERE/"q8-k18-outside.json").read_bytes())
    high97=[r["word"] for r in census["new_high"] if len(r["word"])==97]
    assert high97==[key(unoriented(opt[:97]))]
    nr=len(reports[14]["reversible"])
    placement_count=(84-nr)*177+nr*89
    receipt=dict(departures=reports,central_marked_cases_13=placement_count,matches_190=sum(r[0]==190 for r in matches.values()),
                 matches_191=sum(r[0]==191 for r in matches.values()),high_to_source=matches,
                 eight_cube=dict(two_donors=[99,901],missing_offsets=missing,
                                 missing_word=key(relabel(opt[80:])),unique_97=high97[0]))
    (HERE/"independent-audit.json").write_text(json.dumps(receipt,separators=(",",":"))+"\n",encoding="utf8")
    print("overlap joins",[(k,row["count"]) for k,row in reports.items()],"high matches",len(matches),"eight-cube sole missing offset",missing,
          "reversible 14-shapes",nr,"central marked cases",placement_count)


if __name__=="__main__":main()
