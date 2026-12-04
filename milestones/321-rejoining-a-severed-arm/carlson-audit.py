"""Reconstruct the six 192-edge instances without calling a solver or the original encoder."""
from functools import cache
from hashlib import sha256
from itertools import combinations
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip
import json
import sys


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "243-coil-opening"))
from arc_sat import Formula


def guarded_degree(cnf, choices, lower, upper, guard):
    if upper < 0 or lower > len(choices):
        cnf.clauses.append(guard)
        return
    if upper < len(choices):
        cnf.clauses.extend(guard + [-x for x in group] for group in combinations(choices, upper + 1))
    if lower > 0:
        cnf.clauses.extend(guard + list(group) for group in combinations(choices, len(choices) - lower + 1))


@cache
def capacity4():
    """Largest linear forest in each induced subgraph of Q4, by leaf removal."""
    table = bytearray(1 << 16)
    near = [sum(1 << (v ^ (1 << i)) for i in range(4)) for v in range(16)]
    for mask in range(1, 1 << 16):
        active = [i for i in range(16) if mask & (1 << i)]
        rest = mask
        if all((near[i] & mask).bit_count() <= 2 for i in active):
            while rest:
                leaves = sum(1 << i for i in active if rest >> i & 1 and (near[i] & rest).bit_count() <= 1)
                if not leaves:
                    break
                rest ^= leaves
        if rest == 0:
            table[mask] = len(active)
        else:
            table[mask] = max(table[mask ^ (1 << j)] for j in active)
    return table


@cache
def faces(d):
    result = []
    for axes in combinations(range(8), d):
        offsets = [sum(1 << a for j, a in enumerate(axes) if i >> j & 1) for i in range(1 << d)]
        for start in range(256):
            if not (start & offsets[-1]):
                result.append(tuple(start + v for v in offsets))
    return result


def face_constraints(f, chosen, fixed):
    table = capacity4()
    for dim, cap in ((2, 3), (3, 5)):
        assert table[(1 << (1 << dim)) - 1] == cap
        for face in faces(dim):
            xs = [chosen[v] for v in face if v in chosen]
            f.clauses.extend([-x for x in group] for group in combinations(xs, cap + 1))
    for dim in (3, 4):
        for face in faces(dim):
            allowed = sum(1 << i for i, v in enumerate(face) if v in chosen)
            required = sum(1 << (8 + i) for i, v in enumerate(face) if v in fixed) if dim == 3 else 0
            cap = table[required | allowed] - required.bit_count()
            assert cap >= 0
            xs = [chosen[v] for v in face if v in chosen]
            if cap < len(xs):
                if comb(len(xs), cap + 1) <= 64:
                    f.clauses.extend([-x for x in group] for group in combinations(xs, cap + 1))
                else:
                    f.at_most(xs, cap)


def encode(parent, returns, end_parity, edges=192, ports=None, cycles=()):
    fixed = set(parent) | set(returns)
    historic = ports is None
    if ports is None:
        ports = (parent[0], parent[-1])
    crossings = set(ports) | set(returns)
    fixed_ends = ({parent[0], parent[-1]} - set(ports)) | set(returns)
    f = Formula()
    select = {v: f.variable() for v in range(256) if v in crossings or v not in fixed}
    for v in sorted(crossings):
        f.clauses.append([select[v]])
    counts = []
    end = {}
    for colour in (0, 1):
        total = (edges + 1) // 2 + int(edges % 2 == 0 and colour == end_parity)
        far_count = total - sum(v.bit_count() % 2 == colour for v in fixed)
        counts.append(far_count)
        opposite_sites = [v for v in select if (256 + v).bit_count() % 2 == colour]
        f.exactly([select[v] for v in opposite_sites], far_count)
        required = (1 if edges % 2 else 2 * int(colour == end_parity)) - sum(v.bit_count() % 2 == colour for v in fixed_ends)
        assert required >= 0
        if not historic and required:
            end.update({v: f.variable() for v in opposite_sites})
            f.exactly([end[v] for v in opposite_sites], required)
    assert sum(counts) == edges + 1 - len(parent) - len(returns)
    if historic:
        end = {v: f.variable() for v in select if (256 + v).bit_count() % 2 == end_parity}
        f.exactly(list(end.values()), 2 - len(returns))
    for v, x in select.items():
        near = [select[v ^ (1 << i)] for i in range(8) if (v ^ (1 << i)) in select]
        external = int(v in crossings)
        if v in end:
            tip = end[v]
            f.clauses.append([-tip, x])
            guarded_degree(f, near, 1 - external, 2 - external, [-x])
            guarded_degree(f, near, 0, 1 - external, [-tip])
            guarded_degree(f, near, 2 - external, len(near), [-x, tip])
        else:
            guarded_degree(f, near, 2 - external, 2 - external, [-x])
    face_constraints(f, select, fixed)
    for cycle in cycles:
        ring = set(cycle)
        assert len(ring) == len(cycle) and ring
        assert all((v in fixed if v < 256 else v-256 in select) for v in ring)
        assert all(sum((v ^ w).bit_count() == 1 for w in ring) == 2 for v in ring)
        f.clauses.append([-select[v-256] for v in sorted(ring) if v >= 256])
    return f, counts


def validate_proof(case, cnf, output):
    hash_cnf = cnf.save(output)
    assert hash_cnf == case["cnf_sha256"] and len(cnf.clauses) == case["clauses"]
    proof = HERE / "return-proofs" / case["proof"]
    assert proof.name == hash_cnf + ".lrat.gz"
    h = sha256()
    with gzip.open(proof, "rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 16), b""):
            h.update(chunk)
    assert h.hexdigest() == case["raw_sha256"]
    assert case["replay"].startswith(f"VERIFIED UNSAT variables={cnf.count} input_clauses={len(cnf.clauses)} ")
    return dict(variables=cnf.count, clauses=len(cnf.clauses), independent_cnf_sha256=hash_cnf, proof_sha256=h.hexdigest())


def verify_witness(parent, path, length):
    assert len(path) == len(set(path)) == length + 1 and all(v in range(512) for v in path)
    assert any(path[i:i+len(parent)] in (parent, parent[::-1]) for i in range(len(path) - len(parent) + 1))
    for j, v in enumerate(path):
        for i in range(j):
            assert ((v ^ path[i]).bit_count() == 1) == (j == i + 1)


def other_lengths(parent, holes, lengths):
    audit_file = HERE / "carlson-length-audit.json"
    results = json.loads(audit_file.read_bytes()) if audit_file.exists() else {}
    with TemporaryDirectory() as scratch:
        for length in lengths:
            reported = json.loads((HERE / f"carlson-{length}.json").read_bytes())["decisions"]
            cases = {}
            for nports in (1, 2):
                for ports in combinations((parent[0], parent[-1]), nports):
                    for nreturns in range(nports + 1):
                        for chosen in combinations(holes, nreturns):
                            for colour in range(1 if length % 2 else 2):
                                tag = ".".join(map(str,ports)) + "/" + ".".join(map(str,chosen)) + "/" + str(colour)
                                case = reported.get(tag, {})
                                fixed_ends = ({parent[0], parent[-1]} - set(ports)) | set(chosen)
                                imbalance = any(sum(v.bit_count() % 2 == q for v in fixed_ends) >
                                                (1 if length % 2 else 2 * int(q == colour)) for q in (0,1))
                                if case.get("status") == "excluded":
                                    cnf, pops = encode(parent, chosen, colour, length, ports, case["cycles"])
                                    cases[tag] = validate_proof(case, cnf, Path(scratch) / "length.cnf") | {"far_face_global_colours":pops}
                                elif case.get("status") == "witness":
                                    verify_witness(parent, case["path"], length)
                                    cases[tag] = "verified witness"
                                elif nports == 1 and length > 187 + int(bool(chosen)):
                                    cases[tag] = "one-crossing bound plus any final return"
                                elif imbalance:
                                    cases[tag] = "endpoint colours"
                                else:
                                    assert case.get("status") in (None, "open")
                                    cases[tag] = "open"
            assert set(reported) <= set(cases)
            results[str(length)] = dict(complete="open" not in cases.values(), cases=cases)
            print(length, "open", sum(v == "open" for v in cases.values()),
                  "verified witnesses", sum(v == "verified witness" for v in cases.values()))
    audit_file.write_text(json.dumps(results, separators=(",",":")) + "\n")


def main():
    record = json.loads((HERE / "carlson-192.json").read_bytes())
    inventory = HERE.parent / "248-rooted-arm-capacity/parents.json"
    parent, = [d["path"] for d in json.loads(inventory.read_bytes())["rows"] if d["edges"] == 98]
    assert parent == record["donor"]
    assert len(set(parent)) == len(parent) == 99 and all(v in range(256) for v in parent)
    for j, v in enumerate(parent):
        for k in range(j):
            assert ((v ^ parent[k]).bit_count() == 1) == (k + 1 == j)
    holes = [v for v in range(256) if all((v ^ x).bit_count() > 1 for x in parent)]
    assert holes == record["holes"]
    for end in (parent[0], parent[-1]):
        assert holes == [v for v in range(256) if all((v ^ x).bit_count() > 1 for x in parent if x != end)]
    assert all((v ^ w).bit_count() > 1 for v, w in combinations(holes, 2))
    old = json.loads((HERE.parent / "249-long-parent-joins/audit98.json").read_bytes())
    assert sha256(inventory.read_bytes()).hexdigest() == old["inputs"]["milestones/248-rooted-arm-capacity/parents.json"]
    caps = {case["root"]:case["partner"]["upper"] for case in old["cases"]}
    assert set(caps) == {parent[0], parent[-1]} and max(caps.values()) == 88
    report = {}
    with TemporaryDirectory() as scratch:
        output = Path(scratch) / "independent.cnf"
        for size in range(3):
            for selected in combinations(holes, size):
                for parity in (0, 1):
                    tag = ("-".join(str(v) for v in selected) or "none") + f"-p{parity}"
                    case = record["decisions"][tag]
                    if any(v.bit_count() % 2 != parity for v in selected):
                        assert case["status"] == "parity"
                        report[tag] = "excluded by endpoint colours"
                        continue
                    assert case["status"] == "excluded" and case["cycles"] == []
                    cnf, pops = encode(parent, selected, parity)
                    report[tag] = validate_proof(case, cnf, output) | {"far_face_global_colours":pops}
    assert set(report) == set(record["decisions"]) and sum(isinstance(v, dict) for v in report.values()) == 6
    result = dict(terminal_ceiling=98 + 1 + max(caps.values()) + 1, holes=holes, cases=report,
                  capacity_method="independent degree bound and iterative leaf deletion for every Q4 mask",
                  scope="Reconstructed geometry, cardinalities, degrees, face bounds, six CNFs and uncompressed proof hashes. The base totaliser and DIMACS writer are shared. LRAT replay receipts are those of the original native checker.")
    (HERE / "carlson-audit.json").write_text(json.dumps(result, separators=(",", ":")) + "\n")
    print("14 cases, with six matching formulas and archived proof digests")
    if len(sys.argv) > 1:
        other_lengths(parent, holes, list(map(int, sys.argv[1:])))


if __name__ == "__main__":
    main()
