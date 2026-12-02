"""Reconcile the Q9 lift, copy and splice counts with the published catalogues."""
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent


def read(file):
    return json.loads(file.read_bytes())


def main():
    results = {}
    for bank,count in (("near190",1042),("records",131)):
        copy_cases = {}
        seam_cases = {}
        for kind in ("star","d2-2-nonstar","d3-3-nonstar"):
            data = read(HERE / "theory" / f"{bank}-0-{count}-{kind}.json")
            assert data["totals"]["pure_wins"] == data["totals"]["corner_wins"] == 0
            copy_cases[kind] = {r["source"]:r["placements"] for r in data["rows"]}
            assert sorted(copy_cases[kind]) == list(range(count))
            d = {"star":-1, "d2-2-nonstar":2, "d3-3-nonstar":3}[kind]
            cases = {}
            seams = corners = 0
            for f in (HERE/"theory").glob(f"four-{bank}-*-d{d}.json"):
                stored = read(f)
                assert not stored["witnesses"]
                for i,n,s,c,w in stored["rows"]:
                    assert i not in cases and w == 0
                    cases[i] = n
                    seams += s
                    corners += c
            assert cases == copy_cases[kind]
            seam_cases[kind] = dict(placements=sum(cases.values()), viable_seams=seams, corner_choices=corners)
        results[bank] = seam_cases
    total = sum(t["placements"] for g in results.values() for t in g.values())
    seams = sum(t["viable_seams"] for g in results.values() for t in g.values())
    assert total==47823 and seams==20
    ports=read(HERE/"lifts/plus4-coverage.json")["total"]
    result=dict(round=312,global_bounds=[191,230],upper_bound_independent_full_rebuild="pending",
                latest_contributor_revision="3f1316a16c2950387cfbe82376d0d29cfe14cafb",
                one_axis_two_change_q9=dict(intervals=193799520,donors_190=1042,donors_191=131,improvements=0),
                two_axis_port_connections=ports,copy_and_splice=results,
                translation_cases=total,nontrivial_weight_four_seams=seams,
                known_q8_optimum=98,q8_two_change_successful_placements=42,q8_four_extra_step_successful_placements=3,
                retained_cross_family_intersection=130,exterior_pairs=7704,minimum_exterior_sites_for_longer_path=3,
                next_decision="PAUSED.md",manuscripts="manuscripts.json")
    (HERE/"checkpoint.json").write_text(json.dumps(result,indent=2)+"\n",encoding="ascii")
    print(total,36*total,seams,ports["port_orders"])


if __name__=="__main__":
    main()
