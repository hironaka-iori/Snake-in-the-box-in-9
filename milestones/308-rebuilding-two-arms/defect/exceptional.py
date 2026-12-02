"""Count one-vertex deficiencies in dimensions five and six."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
THEORY = HERE.parent / "theory"
sys.path.insert(0, str(THEORY))
from saturated import Cube
from face_pairs import CSC


def completions(mask, dimension, cube):
    valid = []
    for v in range(1 << dimension):
        if mask >> v & 1:
            continue
        enlarged = mask | (1 << v)
        if any((enlarged >> w & 1) and sum(enlarged >> (w ^ (1 << j)) & 1 for j in range(dimension)) > 2
               for w in range(1 << dimension)):
            continue
        if cube.forest(enlarged):
            valid.append(v)
    return valid


def deficient_vertex(mask, dimension):
    x = 0
    points = [p for p in range(1 << dimension) if mask >> p & 1]
    for j in range(dimension):
        ones = sum(p >> j & 1 for p in points)
        assert ones in ((1 << (dimension-2))-1, 1 << (dimension-2))
        if 2*ones < len(points):
            x |= 1 << j
    return x


def main():
    base = (THEORY / "DirectFaces.cs").read_text()
    old = "if(v==16) saturated.Add(selected);"
    assert base.count(old)==1
    source = base.replace(old,"saturated.Add(selected);")
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        cs, exe = work/"Dense.cs", work/"dense.exe"
        cs.write_text(source, encoding="ascii")
        subprocess.run([str(CSC),"/nologo","/optimize+",f"/out:{exe}",str(cs)],check=True)
        subprocess.run([str(exe),str(work/"table"),str(work/"masks")],check=True)
        masks = list(map(int,(work/"masks").read_text().splitlines()))
    small = [s for s in masks if s.bit_count()==15]
    full = [s for s in masks if s.bit_count()==16]
    assert (len(small),len(full))==(52832,1772)
    cube5, cube6 = Cube(5), Cube(6)
    repairs5 = {s^(1<<v) for s in full for v in range(32) if s>>v&1}
    assert len(repairs5)==len(full)*16 and repairs5<=set(small)
    five_bad = next(s for s in small if s not in repairs5)
    firsts = json.loads((THEORY/"direct_faces.json").read_bytes())["orbits_of_16"]
    prototype6 = json.loads((THEORY/"saturated.json").read_bytes())["6"]["orbits"]
    full6 = {s for row in prototype6 for s in cube6.orbit(int(row["mask"]))}
    # With the first facet saturated, the deficient vertex must be in the second facet.
    repairs_per_first = {}
    for row in firsts:
        a = row["mask"]
        repairs_per_first[a] = {((s>>32) ^ (1<<v)) for s in full6 if s & ((1<<32)-1)==a
                                for v in range(32) if (s>>32)>>v & 1}
    tight = {s:cube5.degree_two(s) for s in small}
    total6=repair6=0
    sizes=Counter()
    six_bad=None
    for row in firsts:
        a=row["mask"]; a_tight=cube5.degree_two(a); weight=2*row["orbit"]
        for b in small:
            cross=a&b
            if cross & (a_tight|tight[b]):
                continue
            combined=a|(b<<32)
            if cross.bit_count()>1 and not cube6.forest(combined):
                continue
            total6+=weight
            sizes[31-sum(cube6.edge_counts(combined))]+=weight
            if b in repairs_per_first[a]:
                repair6+=weight
            elif six_bad is None:
                six_bad=combined
    assert repair6==len(full6)*32
    result={"dense_enumerator_sha256":sha256(source.encode("ascii")).hexdigest(),"5":{"total":len(small),"repairable":len(repairs5)},
            "6":{"total":total6,"repairable":repair6,"components":dict(sorted(sizes.items()))}}
    for dim,ex,cube in ((5,five_bad,cube5),(6,six_bad,cube6)):
        if ex is not None:
            assert completions(ex,dim,cube)==[]
            result[str(dim)]["example_without_completion"]={"vertices":[v for v in range(1<<dim) if ex>>v&1],
                "unique_candidate_from_facets":deficient_vertex(ex,dim),"all_successful_additions":[]}
    (HERE/"exceptional.json").write_text(json.dumps(result,indent=2)+"\n",encoding="ascii")
    print({d:(result[d]["total"],result[d]["repairable"]) for d in ["5","6"]})


if __name__=="__main__":
    main()
