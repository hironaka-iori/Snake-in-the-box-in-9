"""Record the aligned 191-edge donor and a short repair with exact native support."""
from itertools import groupby
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent


def describe(path):
    assert len(path)==len(set(path)) and all(0<=v<512 for v in path)
    pairs = 0
    adjacent = 0
    for j,v in enumerate(path):
        for i,u in enumerate(path[:j]):
            hamming_one = (u^v).bit_count()==1
            assert hamming_one == (j-i==1)
            adjacent += hamming_one
            pairs += 1
    runs = []
    for facet,vertices in groupby(path,key=lambda v:v>>8):
        run = list(vertices)
        runs.append(dict(facet=facet,edges=len(run)-1,endpoints=[run[0],run[-1]]))
    return dict(edges=len(path)-1,endpoints=[path[0],path[-1]],distinct_vertices=len(set(path)),
                adjacent_pairs=adjacent,total_pairs=pairs,facet_runs=runs,vertices=path)


def main():
    record = json.loads((HERE/"short-return-donors.json").read_bytes())["records"]["all_99_site_matches"]
    sources = []
    for r in record:
        sources.append({k:v for k,v in r.items() if k!="path"})
    original = record[0]["path"]
    assert record[0]["archive_index"] == 18
    start = original.index(34)
    assert original[start:start+5] == [34,42,298,362,354]
    repaired = original[:start+1]+[290]+original[start+4:]
    seed = dict(archive_191_index=18,designated_long_representative=0,extra_native_site=42,
                all_four_attaining_isometries=sources, **describe(original))
    snake = dict(archive_191_index=18,designated_long_representative=0,
                 replaced_segment=[34,42,298,362,354],new_segment=[34,290,354],**describe(repaired))
    # Get the target from its native components rather than from the donor being audited.
    parent = HERE.parents[1]/"329-moving-a-return-port"
    runs = json.loads((parent/"short-return-73.json").read_bytes())["fixed_runs"]
    short = json.loads((parent/"longer-short-families.json").read_bytes())["short"]
    long = json.loads((parent/"geometry/catalogue.json").read_bytes())["records-any"]["ordered_vertices"]
    long = [list(g) for k,g in groupby(long,key=lambda v:v>>8) if k==0][1]
    expected = set(runs["0"]+runs["6"]+short+long)
    assert len(expected) == 99 and {v for v in repaired if v<256} == expected
    ports = [short[0],short[-1],long[0],long[-1]]
    assert all(v+256 in repaired for v in ports)
    snake.update(native_occupied_sites=sorted(expected),crossing_return_tips=ports)
    for name,row in (("return-witness-191-18",seed),("return-witness-189",snake)):
        (HERE/(name+".json")).write_text(json.dumps(row,separators=(",",":"))+"\n",encoding="ascii",newline="\n")
        print(name,row["edges"],row["total_pairs"],row["facet_runs"])


if __name__ == "__main__":
    main()
