"""Reduce the balanced-facet search to relative placements of two saturated seven-cubes."""
from hashlib import sha256
import json
import subprocess
import sys
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parents[1] / "308-rebuilding-two-arms" / "theory"
sys.path.insert(0, str(PREVIOUS))
from saturated import Cube
from face_pairs import CSC


def relative_pairs(cube, lower, all_masks):
    # A subgroup suffices. Each operation below is a cube isometry
    # fixing the lower mask, so no geometrically distinct case is lost.
    moves = [(cube.low[j], 1 << j) for j in range(7)]
    for i, j in combinations(range(7), 2):
        moves.append(((cube.full ^ cube.low[i]) & cube.low[j], (1 << j) - (1 << i)))
    def act(mask, move):
        low, shift = move
        difference = (mask ^ (mask >> shift)) & low
        return mask ^ difference ^ (difference << shift)
    actions = [(i,) for i, m in enumerate(moves) if act(lower, m) == lower]
    for i, j in combinations(range(len(moves)), 2):
        if act(lower, moves[i]) != lower and act(act(lower, moves[i]), moves[j]) == lower:
            actions.append((i, j))
    unseen = all_masks.copy()
    while unseen:
        rep = min(unseen)
        frontier = [rep]
        unseen.remove(rep)
        for v in frontier:
            for action in actions:
                other = v
                for i in action:
                    other = act(other, moves[i])
                if other in unseen:
                    frontier.append(other)
                    unseen.remove(other)
        yield rep, len(frontier)


def main():
    cube = Cube(7)
    previous = json.loads((PREVIOUS / "saturated.json").read_bytes())["7"]
    reps = [int(row["mask"]) for row in previous["orbits"]]
    masks = set().union(*(cube.orbit(x) for x in reps))
    assert len(masks) == previous["labelled"] == 9424
    jobs = []
    full = Cube(8)
    for i, lower in enumerate(reps):
        pairs = list(relative_pairs(cube, lower, masks))
        assert sum(size for _, size in pairs) == len(masks)
        for upper, size in pairs:
            joined = lower | (upper << 128)
            ordinary = not ((lower & upper) & (cube.degree_two(lower) | cube.degree_two(upper)))
            if ordinary and full.forest(joined):
                continue
            jobs.append((i, lower, upper, size))
        print("Relative placements", i, len(pairs), flush=True)
    low64 = (1 << 64) - 1
    with TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        data = tmp / "jobs"
        exe = tmp / "facet.exe"
        report = tmp / "results"
        data.write_text("".join(f"{i} {a&low64} {a>>64} {b&low64} {b>>64} {s}\n"
                                for i, a, b, s in jobs))
        subprocess.run([str(CSC), "/nologo", "/optimize+", "/out:"+str(exe), str(HERE/"Facet122.cs")], check=True)
        subprocess.run([str(exe),str(data),str(report)],check=True)
        rows=list(map(int,report.read_text().splitlines()))
    record=dict(relative_pairs_with_nonsaturated_union=len(jobs),raw_upper_placements=sum(j[3] for j in jobs),
                source_sha256=sha256((HERE/"Facet122.cs").read_bytes()).hexdigest(),
                stage_codes=["initial obstruction","component enumeration","unresolved"],
                first_obstruction=rows.count(0),component_enumeration=rows.count(1),unresolved=rows.count(2),
                coverage=[[i,str(b),s,code] for (i,a,b,s),code in zip(jobs,rows)])
    assert len(rows)==len(jobs) and record["unresolved"]==0
    (HERE/"facet122.json").write_text(json.dumps(record,separators=(",",":"))+"\n")
    print({k:v for k,v in record.items() if k!="coverage"},flush=True)


if __name__=="__main__":
    main()
