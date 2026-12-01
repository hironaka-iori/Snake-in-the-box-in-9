"""Check every retained exclusion against its prior decision and its labelled cube image."""
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
import json
import subprocess

from fold_audit import source_path
from witness_audit import HERE, PREVIOUS, ROOT, check_path, latest, read, shape


PREVIOUS_REVISION = "429cae31444528bd3c6fc209586e623cb4a72f4f"
PREFIX_REVISION = "01afcb56adfbcc81bd5ea802e58e585d908cdec4"
EARLIER = HERE.parent / "294-wider-free-block"


@lru_cache(maxsize=None)
def published(path, revision=PREVIOUS_REVISION):
    name = path.relative_to(ROOT).as_posix()
    raw = subprocess.check_output(["git", "show", f"{revision}:{name}"], cwd=ROOT)
    if path.suffix == ".jsonl":
        return {r["id"]: r for r in map(json.loads, raw.splitlines())}
    return json.loads(raw)


def shape_key(p):
    return "".join(map(str, shape(p)))


@lru_cache(maxsize=1)
def bridge_cases():
    ledger = published(EARLIER / "bridge-decisions.jsonl")
    entries = published(EARLIER / "short-middles.json")["classes"]
    entry, = (r for r in entries.values() if len(r["path"]) == 81)
    parent = source_path("donor", 48)
    a, b = entry["indices"]
    assert parent[a:b+1] == entry["path"]
    result = {}
    for row in ledger.values():
        if row["status"] == "excluded":
            p = parent[a-row["left"]:b+1+row["right"]]
            result[shape_key(p)] = (p, row)
    return result


@lru_cache(maxsize=None)
def source(tag, key):
    if tag == "294-bridge":
        p, row = bridge_cases()[key]
        ledger = "294-wider-free-block/bridge-decisions.jsonl"
    elif tag == "294-short-middle":
        p = published(EARLIER / "short-middles.json")["classes"][key]["path"]
        row = published(EARLIER / "short-middle-decisions.jsonl")[key]
        ledger = "294-wider-free-block/short-middle-decisions.jsonl"
    elif tag.startswith("295-prefix"):
        size = int(tag.removeprefix("295-prefix"))
        p = published(PREVIOUS / f"prefix{size}.json")[key]["path"]
        row = published(PREVIOUS / f"prefix{size}-at191.jsonl")[key]
        ledger = f"295-short-connectors/prefix{size}-at191.jsonl"
    else:
        assert tag == "296-prefix8"
        ledger = HERE.name + "/prefix-191.jsonl"
        p = published(PREVIOUS / "prefix8.json")[key]["path"]
        row = published(HERE / "prefix-191.jsonl", PREFIX_REVISION)[key]
        assert current_prefixes()[key] == row
    check_path(p)
    assert shape_key(p) == key and row["status"] == "excluded"
    assert row["dimension"] == 9 and row["blocks"] == [[0, len(p)-1]]
    assert row["replay"].startswith("VERIFIED UNSAT")
    assert row["proof"] == row["cnf_sha256"] + ".lrat.gz"
    return p, row, ledger


@lru_cache(maxsize=1)
def current_prefixes():
    return latest(HERE / "prefix-191.jsonl")


def audit():
    cases = published(PREVIOUS / "connectors.json")["classes"]
    cores = {o["interior"][0]: c["path"] for c in cases.values() for o in c["occurrences"]
             if o["pair"] == "88-forward-reverse" and len(o["interior"]) == 1}
    results = {}
    refs = {}
    terms = defaultdict(dict)
    for threshold in (191, 192):
        file = HERE / f"patterns{threshold}.json"
        data = read(file)
        assert data["target"] == threshold
        result = {}
        for label, group in data["bridges"].items():
            bridge = int(label)
            core = cores[bridge]
            counts = Counter()
            by_term = {}
            for rec in group["minimal"]:
                original, row, ledger = source(rec["source"], rec["key"])
                assert row["target"] <= threshold
                ref = (ledger, row["id"], row["target"], row["cnf_sha256"], row["raw_sha256"])
                refs[rec["source"], rec["key"]] = ref
                perm = rec["perm"]
                shift = rec["translation"]
                assert sorted(perm) == list(range(9)) and 0 <= shift < 512
                p = original[::-1] if rec["reverse"] else original
                image = [shift ^ sum(1 << perm[j] for j in range(9) if u & (1 << j)) for u in p]
                start = rec["start"]
                left, right = rec["left"], rec["right"]
                assert len(left) == max(0, -start) and len(right) == max(0, start+len(p)-len(core))
                assert max(len(left), len(right)) <= data["radius"]
                union = left + core + right
                offset = len(left)+start
                assert union[offset:offset+len(p)] == image
                check_path(union)
                term = frozenset(left+right)
                assert term == set(image) - set(core) and term not in by_term
                by_term[term] = ref
                counts[rec["source"]] += 1
            assert all(not any(s < t for s in by_term) for t in by_term)
            terms[threshold][bridge] = by_term
            result[bridge] = dict(masks=len(by_term), source_counts=counts)
        results[file.name] = dict(sha256=sha256(file.read_bytes()).hexdigest(), bridges=result)
    exceptions = []
    for b in cores:
        old, new = terms[191][b], terms[192][b]
        assert all(any(s <= t for s in new) for t in old)
        for t in new:
            if not any(s <= t for s in old):
                ledger, key, target, cnf, proof = new[t]
                exceptions.append(dict(bridge=b, vertices=sorted(t), ledger=ledger, decision_id=key,
                                       threshold=target, cnf_sha256=cnf, proof_sha256=proof))
    proof_refs = [list(refs[k]) for k in sorted(refs)]
    results["source_decisions"] = len(set(refs.values()))
    results["decision_references_sha256"] = sha256(json.dumps(proof_refs, separators=(",", ":")).encode()).hexdigest()
    results["threshold_192_additions"] = exceptions
    results["294_bridge_source_ids"] = {k[1]: r[1] for k, r in refs.items() if k[0] == "294-bridge"}
    return results


if __name__ == "__main__":
    print(json.dumps(audit(), indent=2))
