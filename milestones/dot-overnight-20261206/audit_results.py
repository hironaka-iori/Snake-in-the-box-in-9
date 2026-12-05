"""Independent finite checks for the two input queues and their result ledger."""
import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path


def is_path(path):
    return len(path) == len(set(path)) and all(
        ((a ^ b).bit_count() == 1) == (j == i + 1)
        for i, a in enumerate(path) for j, b in enumerate(path) if j > i
    )


def max_linear_forest(dim):
    vertices = range(1 << dim)
    neighbors = [tuple(u ^ (1 << b) for b in range(dim)) for u in vertices]
    for size in range(len(vertices), 0, -1):
        for subset in combinations(vertices, size):
            unseen = set(subset)
            near = {u: set(neighbors[u]) & unseen for u in subset}
            if any(len(n) > 2 for n in near.values()):
                continue
            acyclic = True
            while unseen:
                component = [unseen.pop()]
                for u in component:
                    nxt = near[u] & unseen
                    unseen -= nxt
                    component.extend(nxt)
                if sum(len(near[u]) for u in component) != 2 * (len(component) - 1):
                    acyclic = False
                    break
            if acyclic:
                return size
    return 0


def audit_result(case, record):
    run, ret = case['run'], case['ret']
    native = set(run + ret)
    assert is_path(run) and is_path(ret)
    assert all(0 <= u < 256 for u in native)
    assert len(native) == len(run) + len(ret)
    assert not any((v ^ u).bit_count() == 1 for v in run for u in ret)
    assert set(case['ports']) | set(case['nativeTips']) == {run[0],run[-1],ret[0],ret[-1]}
    assert not set(case['ports']) & set(case['nativeTips'])
    assert {ret[0],ret[-1]} <= set(case['ports'])
    if '-long-' in case['label']:
        bridge = int(case['label'].rsplit('-b',1)[1])
        assert 0 <= bridge <= 98
        assert len(run) + len(ret) + 1 + bridge == case['target'] > 192
        assert len(case['nativeTips']) == 1
        assert case['forcedOppEnd'] in {ret[0],ret[-1]}
        assert ((case['nativeTips'][0] ^ (case['forcedOppEnd']+256)).bit_count() % 2
                == case['target'] % 2)
    if record is None:
        return 'not_completed'
    assert case['label'] == record['label'] and case.get('target',192) == record['target']
    status = record['status']
    if status == 'witness':
        path = record['path']
        assert len(path) == case.get('target',192) + 1 and is_path(path)
        assert all(0 <= u < 512 for u in path)
        assert set(u for u in path if u < 256) == native
        assert {u for u in native if u + 256 in path} == set(case['ports'])
        assert {u for u in (path[0],path[-1]) if u < 256} == set(case['nativeTips'])
        if 'forcedOppEnd' in case:
            assert case['forcedOppEnd'] + 256 in (path[0],path[-1])
    if status == 'certificate_checked':
        sha = record['sha256']
        assert set(sha) == {'case.cnf', 'proof.drat'}
        for digest in sha.values():
            assert len(digest) == 64 and len(bytes.fromhex(digest)) == 32
    return status


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--summary', default='snapshot-summary.json')
    args = parser.parse_args()
    caps = {dim:max_linear_forest(dim) for dim in (3,4)}
    assert caps == {3:5,4:8}
    summary = json.loads(Path(args.summary).read_text())
    records = {row['label']:row for row in summary['rows']}
    assert len(records) == len(summary['rows'])
    assert Counter(x['status'] for x in records.values()) == summary['counts']
    seen, counts = set(), {}
    for filename in ('priority.json', 'wider.json', 'wider-longer.json'):
        if not Path(filename).exists():
            continue
        queue = json.loads(Path(filename).read_text())
        counts[filename] = dict(Counter(
            audit_result(case, records.get(case['label'])) for case in queue
        ))
        assert len({case['label'] for case in queue}) == len(queue)
        assert not seen & {case['label'] for case in queue}
        seen |= {case['label'] for case in queue}
    assert records.keys() <= seen
    print(json.dumps({'max_linear_forest_vertices_by_face_dimension':caps,
                      'queue_counts':counts}, indent=2))


if __name__ == '__main__':
    main()
