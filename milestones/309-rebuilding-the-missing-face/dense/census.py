"""Count dense induced linear forests by component count around their unique saturated template."""
from collections import Counter, defaultdict
import json
from math import comb
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
PREV = HERE.parents[1] / "308-rebuilding-two-arms"


def paths(vertices, n):
    adjacent = {v: [v^(1<<i) for i in range(n) if v^(1<<i) in vertices] for v in vertices}
    assert all(len(row)<=2 for row in adjacent.values())
    todo = set(vertices)
    parts = []
    for v in sorted(vertices):
        if v not in todo or len(adjacent[v])>1:
            continue
        run = []
        while v in todo:
            todo.remove(v)
            run.append(v)
            v = next((u for u in adjacent[v] if u in todo),None)
        parts.append(run)
    assert not todo
    return parts


def local_choices(path, contacts, limit):
    n = len(path)
    choices = {}
    for removed in range(1<<n):
        d = removed.bit_count()
        if d>limit:
            continue
        kept = ((1<<n)-1)^removed
        touched = kept & contacts
        h = touched.bit_count()
        if h>2 or (touched & (kept<<1) & (kept>>1)):
            continue
        if h==2:
            first = (touched & -touched).bit_length()-1
            last = touched.bit_length()-1
            interval = ((1<<(last-first+1))-1)<<first
            if (kept & interval) == interval:
                continue
        starts = kept & ~(kept<<1)
        key = (d, starts.bit_count()-1, h)
        if key in choices:
            choices[key][0]+=1
        else:
            choices[key] = [1, tuple(v for i,v in enumerate(path) if removed>>i&1)]
    return choices


def count_subsets(parts, contacts, limit):
    # Handle the paths adjacent to the added vertex first: most of their
    # adjacent vertices must be removed before any other deletions are possible.
    order = sorted(range(len(parts)),key=lambda i:-contacts[i].bit_count())
    states = {(0,0,0):[1,()]}
    for i in order:
        choices = local_choices(parts[i],contacts[i],limit)
        updated = {}
        for (a,b,h),(count,witness) in states.items():
            for (x,y,z),(ways,deleted) in choices.items():
                if a+x>limit or h+z>2:
                    continue
                key = (a+x,b+y,h+z)
                if key in updated:
                    updated[key][0]+=count*ways
                else:
                    updated[key]=[count*ways,witness+deleted]
        states = updated
    return states


def main(n, extended=False):
    assert 6<=n<=9
    max_deficit = 3*n-18 if extended else (1 if n==6 else 2*n-11)
    half = 1<<(n-1)
    full_count = 0
    tables = [Counter() for _ in range(max_deficit+1)]
    outliers = [Counter() for _ in range(max_deficit+1)]
    extrema = {}
    orbit_reports = []
    base = json.loads((PREV/"theory/direct_faces.json").read_bytes())["orbits_of_16"]
    for row in base:
        rep = row["mask"]
        axes_used = sum(v>0 for v in row["axis_edge_counts"])
        weight = row["orbit"]*comb(n,axes_used)//comb(5,axes_used)
        full_count += weight
        selected = {v for v in range(2*half) if (rep>>(v&31)&1)^((v>>5).bit_count()&1)}
        assert len(selected)==half
        parts = paths(selected,n)
        signatures = defaultdict(list)
        signatures[None]=[(None,[0]*len(parts))]
        if n>=7:
            for z in range(2*half):
                if z in selected:
                    continue
                contacts = [sum(1<<i for i,v in enumerate(run) if (v^z).bit_count()==1) for run in parts]
                types = []
                for run,mask in zip(parts,contacts):
                    backward = sum((mask>>i&1)<<(len(run)-1-i) for i in range(len(run)))
                    types.append((len(run),min(mask,backward)))
                signatures[tuple(sorted(types))].append((z,contacts))
        by_deficit = Counter()
        for sites in signatures.values():
            z,contacts=sites[0]
            added=int(z is not None)
            states=count_subsets(parts,contacts,max_deficit+added)
            for (d,delta,h),(ways,deleted) in states.items():
                deficit=d-added
                assert deficit>=0
                k=len(parts)+delta+added-h
                quantity=ways*weight*len(sites)
                tables[deficit][k]+=quantity
                by_deficit[deficit]+=quantity
                if added:
                    outliers[deficit][k]+=quantity
                if k in extrema and extrema[k]["deficit"]<=deficit:
                    continue
                witness=selected-set(deleted)
                if added:
                    witness.add(z)
                verified=paths(witness,n)
                assert len(witness)==half-deficit and len(verified)==k
                extrema[k]=dict(components=k,edges=half-deficit-k,deficit=deficit,
                                five_cube_mask=rep,added_vertex=z,deleted_vertices=sorted(deleted))
        orbit_reports.append(dict(five_cube_mask=rep,labelled_templates=weight,outside_contact_types=len(signatures)-1,
                                  counts=dict(sorted(by_deficit.items()))))
    for deficit in range(max_deficit+1):
        assert sum(tables[deficit].values())-sum(outliers[deficit].values())==full_count*comb(half,deficit)
        if deficit<=n-5:
            assert not outliers[deficit]
    results=dict(dimension=n,maximum_deficit=max_deficit,permitted_outsiders=1 if n>=7 else 0,labelled_templates=full_count,orbits=orbit_reports,
                 rows=[dict(deficit=d,vertices=half-d,total=sum(tables[d].values()),one_outside=sum(outliers[d].values()),
                            by_components=dict(sorted(tables[d].items())),one_outside_by_components=dict(sorted(outliers[d].items()))) for d in range(max_deficit+1)],
                 exact_edge_maxima=[extrema[k] for k in sorted(extrema)])
    name=f"q{n}-one-outside" if extended else f"q{n}"
    (HERE/(name+".json")).write_text(json.dumps(results,indent=2)+"\n",encoding="ascii")
    print(n,[(r["deficit"],r["total"],r["one_outside"]) for r in results["rows"]],len(extrema),flush=True)
    return results


if __name__=="__main__":
    for arg in sys.argv[1:]:
        main(int(arg))
