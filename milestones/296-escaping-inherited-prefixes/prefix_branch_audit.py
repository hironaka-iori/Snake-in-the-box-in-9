"""Replay endpoint branches and count a root only after all of its cases close."""
from collections import Counter
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
spec = spec_from_file_location("round296_decision_audit", HERE / "audit.py")
local = module_from_spec(spec)
spec.loader.exec_module(local)
prior = local.prior
from patterns_audit import audit as check_patterns


def children(path, stops):
    offered = []
    for side in (0, 1):
        if stops[side]:
            continue
        tip = path[0] if side == 0 else path[-1]
        rest = path[1:] if side == 0 else path[:-1]
        next_vertices = [v for v in (tip ^ (1 << j) for j in range(9))
                         if all((u ^ v).bit_count() >= 2 for u in rest)]
        offered.append((len(next_vertices), side, sorted(next_vertices)))
    if offered:
        _, side, vertices = min(offered)
        stop = list(stops)
        stop[side] = True
        yield "s", path, tuple(stop)
        for v in vertices:
            yield str(v), ([v]+path if side == 0 else path+[v]), stops


def check_branch(r, p, b, stops, items, certified, extra, work, checker):
    assert r["target"] == 191 and r["bridge"] == b and r["dimension"] == 9
    assert r["blocks"] == [[0, len(p)-1]] and r["stops"] == list(stops)
    snap = r["certified_prefixes"]
    assert snap == sorted(set(snap)) and set(snap) <= certified
    prior.path_valid(p)
    if all(stops):
        assert r["status"] == "capacity" and r["edge_upper"] == len(p)-1 < 191
        return
    geometry = p[::-1] if stops[0] else p
    possible, bound = prior.outside(geometry, any(stops))
    cap, faces = prior.check_faces(p, possible)
    assert r["reach_edge_upper"] == bound and r["face_edge_upper"] == cap
    assert r["edge_upper"] == min(cap, bound)
    masks = local.inherited_masks(items, b, snap) | extra[b]
    pins = set(p)
    if r["status"] == "forbidden":
        mask = frozenset(r["mask"])
        assert mask in masks and mask <= pins
        return
    if r["status"] == "capacity":
        assert min(bound, cap) < 191
        return
    f, x = prior.face_partition.formula(p, possible, faces, 191)
    f.clauses.extend(map(list, local.cuts_for(masks, pins, possible, x)))
    with patch.object(prior, "HERE", HERE):
        prior.verify_decision(r, p, False, "face191", work, checker, f, x)
    if r["status"] == "witness":
        path = r["path"]
        assert any(path[i:i+len(p)] in (p, p[::-1]) for i in range(len(path)-len(p)+1))
        assert all(not z or t in (path[0], path[-1]) for z, t in zip(stops, (p[0], p[-1])))
        assert all(not m <= set(path) for m in masks)


def main():
    _, items = local.load_prefixes()
    eligible = {k for k, (n, s, _, _) in items.items() if n == 8 and s == "open"}
    previous = sum(n == 8 and s in {"excluded", "capacity"} for n, s, _, _ in items.values())
    current = HERE / "prefix-191.jsonl"
    prefix_bytes = current.read_bytes()
    ledger = HERE / "prefix-branches.jsonl"
    branch_bytes = ledger.read_bytes()
    rows = {r["id"]: r for r in map(json.loads, branch_bytes.splitlines())}
    assert len(rows) == len(branch_bytes.splitlines())
    extra_data = json.loads((HERE / "patterns191.json").read_bytes())
    check_patterns()
    extra = {int(k): {frozenset(r["left"]+r["right"]) for r in v["minimal"]}
             for k, v in extra_data["bridges"].items()}
    certified = set()
    roots = {}
    visited = set()
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        checker = prior.closure.cube.rebuild.masks.compilers(work)[0]
        for r in map(json.loads, prefix_bytes.splitlines()):
            k = r["id"]
            assert k in eligible
            if r["status"] == "excluded":
                snap = r["certified_prefixes"]
                assert snap == sorted(set(snap)) and set(snap) <= certified and k not in certified
                _, _, p, examples = items[k]
                b = examples[0][0]
                local.check_row(r, p, b, local.inherited_masks(items, b, snap), work, checker)
                certified.add(k)
        audited_roots = (eligible-certified) | {r["root"] for r in rows.values()}
        assert audited_roots <= eligible
        for root in sorted(audited_roots):
            _, _, p, examples = items[root]
            b = examples[0][0]
            frontier = []
            counts = Counter()
            def visit(q, st, trace):
                key = root + "/" + "/".join(trace)
                if trace:
                    if key not in rows:
                        frontier.append("/".join(trace))
                        return "open"
                    assert key not in visited
                    visited.add(key)
                    r = rows[key]
                    assert r["root"] == root and r["trace"] == list(trace)
                    check_branch(r, q, b, st, items, certified, extra, work, checker)
                    status = r["status"]
                    counts[status] += 1
                    if status in {"capacity", "excluded", "forbidden"}:
                        return "excluded"
                    if status == "witness":
                        return "witness"
                    assert status == "open"
                    if not any(k.startswith(key+"/") for k in rows):
                        frontier.append("/".join(trace))
                        return "open"
                outcomes = [visit(new, flags, trace+(token,)) for token, new, flags in children(q, st)]
                assert outcomes
                if "witness" in outcomes:
                    return "witness"
                return "open" if "open" in outcomes else "excluded"
            status = visit(p, (False, False), ())
            roots[root] = dict(bridge=b, tree_status=status, rows=counts, open_frontier=frontier)
    assert visited == rows.keys()
    by_tree = {k for k, v in roots.items() if v["tree_status"] == "excluded"} - certified
    result = dict(prefix_ledger_sha256=sha256(prefix_bytes).hexdigest(),
                  branch_ledger_sha256=sha256(branch_bytes).hexdigest(),
                  audited_direct_round296_exclusions=len(certified), checked_branch_rows=len(rows),
                  new_root_exclusions=len(by_tree), roots=roots, total_excluded=previous+len(certified)+len(by_tree),
                  still_unexcluded=len(eligible-certified-by_tree))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
