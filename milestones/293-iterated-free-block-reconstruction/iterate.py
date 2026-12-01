"""Finish the peer decisions left open by Round 292 and analyse iteration on shapes."""
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
import json
import sys

HERE = Path(__file__).resolve().parent
PREV = next(HERE.parent.glob("292-*"))
sys.path.insert(0, str(PREV))
import closure
from proof_volumes import ProofVolumes
from transfer import pins


def rows(file):
    return {r["id"]: r for r in map(json.loads, file.read_bytes().splitlines())}


def main():
    original = rows(next((PREV / "closure").glob("*.jsonl")))
    transfers = json.loads((PREV / "transferred.json").read_text())["closure"]
    bank = closure.donors()
    for dest, proof in transfers.items():
        source = original[proof["source"]]
        assert source["status"] == "excluded"
        perm = proof["axis_images"]
        assert sorted(perm) == list(range(9))
        shift = proof["translation"]
        mapped = {shift ^ sum(1 << j for i, j in enumerate(perm) if v & (1 << i))
                  for run in pins(source, bank) for v in run}
        assert mapped == {v for run in pins(original[dest], bank) for v in run}
    log = HERE / "remaining.jsonl"
    latest = rows(log) if log.exists() else {}
    pack = ProofVolumes(HERE / "remaining.zip")
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        tools = closure.cube.rebuild.masks.compilers(work)
        for key, old in original.items():
            if old["status"] != "open" or key in transfers or latest.get(key, {}).get("status") == "excluded":
                continue
            path = bank[old["seed"]][1]
            job = {k: old[k] for k in ("id","seed","dimension","blocks","target")}
            job["path"] = path
            images = closure.compatible(job)
            result = closure.decision(job, int(sys.argv[1]), work, tools, pack, images)
            result["maps"] = list(images.values())
            with log.open("a", encoding="utf8") as f:
                f.write(json.dumps(result, separators=(",",":"))+"\n")
            latest[key] = result
            print(key, result["status"], flush=True)
            if result["status"] == "witness":
                break
    graph = {}
    for row in original.values():
        graph.setdefault(row["seed"],set()).update(m[0] for m in row["maps"])
    def distances(s):
        seen = {s:0}
        queue = [s]
        for v in queue:
            for w in sorted(graph[v] - seen.keys()):
                seen[w] = seen[v]+1
                queue.append(w)
        return seen
    reach = {s:distances(s) for s in graph}
    scc = {tuple(sorted(v for v in rs if s in reach[v])) for s,rs in reach.items()}
    unresolved = [k for k,r in original.items() if r["status"] != "excluded" and k not in transfers and latest.get(k,{}).get("status") != "excluded"]
    result = dict(shapes=len(graph), windows=len(original), open_or_witness=unresolved,
                  directed_pairs=sum(map(len, graph.values())), strongly_connected_components=sorted(scc),
                  reachable_from_marked=reach["191-9"], maximum_finite_distance=max(max(v.values()) for v in reach.values()),
                  distinct_reachable_sizes=dict(Counter(map(len,reach.values()))),
                  directed_neighbours={s:sorted(v) for s,v in graph.items()})
    (HERE/"graph.json").write_text(json.dumps(result,indent=2)+"\n")
    print({k:v for k,v in result.items() if k not in ("directed_neighbours","reachable_from_marked","strongly_connected_components")})
    print("component sizes",sorted(map(len,scc)),"marked reach",len(reach["191-9"]))

if __name__=="__main__":
    main()
