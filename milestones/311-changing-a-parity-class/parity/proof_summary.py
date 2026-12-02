"""Reconcile the independently replayed graph proofs with all primary census rows."""
import gzip
from hashlib import sha256
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def main():
    reached = {}
    masks = set()
    nodes = copies = 0
    volumes = []
    for first in range(0, 86, 10):
        end = min(first + 10, 86)
        report = HERE / f"proofs-3-{first}-{end}.json"
        file = HERE / f"proofs-3-{first}-{end}.jsonl.gz"
        data = json.loads(report.read_bytes())
        assert sha256(file.read_bytes()).hexdigest() == data["trees_sha256"]
        with gzip.open(file, "rt", encoding="ascii") as f:
            local = set()
            for line in f:
                mask, ends, tree = json.loads(line)
                key = int(mask, 16)
                assert key.bit_count() >= 96 and ends == (key.bit_count() == 96)
                assert key not in local and isinstance(tree, list)
                local.add(key)
        assert len(local) == data["distinct_supports"]
        assert [i for i, n in data["classes"]] == list(range(first, end))
        reached.update(data["classes"])
        masks.update(local)
        nodes += data["replayed_nodes"]
        copies += len(local)
        volumes.append(file.name)
    rows = {}
    for p in HERE.glob("omissions-3-from-*-stride-1-0.json"):
        for r in json.loads(p.read_bytes())["complete_classes"]:
            rows[r["index"]] = r["decisions"].get("proposals", 0)
    assert reached == rows and set(reached) == set(range(86))
    result = dict(classes=len(reached), proposed_supports_with_multiplicity=sum(reached.values()),
                  distinct_supports=len(masks), independent_graph_trees_in_volumes=copies,
                  replayed_nodes_including_cross_volume_repetitions=nodes, archives=volumes)
    (HERE / "proof-summary.json").write_text(json.dumps(result, indent=2)+"\n", encoding="ascii")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
