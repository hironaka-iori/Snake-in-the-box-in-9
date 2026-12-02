"""Reconstruct each indexed record and verify its full induced graph independently."""
import gzip
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / '312-lifting-a-donor-interval/lifts'))
from lift import inputs


def verify_path(path, dimension):
    positions = {vertex: i for i, vertex in enumerate(path)}
    assert len(positions) == len(path)
    for i, vertex in enumerate(path):
        assert 0 <= vertex < 1 << dimension
        neighbours = {positions[other] for bit in range(dimension)
                      if (other := vertex ^ (1 << bit)) in positions}
        assert neighbours == {j for j in (i - 1, i + 1) if 0 <= j < len(path)}


def main():
    dimension, records = inputs('records')
    index = json.loads((HERE / 'record-recovery.json').read_bytes())
    examples = json.loads(gzip.decompress((HERE / index['q9_examples_file']).read_bytes()))['examples']
    lookup = index['q9_record_to_both_nongeodesic_example']
    assert len(lookup) == len(records) == 131
    for number, (record, entry) in enumerate(zip(records, lookup)):
        row = examples[entry]
        donor = row['donor']
        shift = row['translation']
        i, j = row['donor_interval']
        s, t, u, v = row['record_port_indices']
        assert row['record'] == number and 0 < i < j < len(donor) - 1
        assert t - s > shift.bit_count() and v - u > shift.bit_count()
        left = record[s:t + 1]
        middle = [x ^ shift for x in donor[i:j + 1]]
        right = record[u:v + 1]
        assert (left[0], left[-1]) == (donor[i], middle[0])
        assert (right[0], right[-1]) == (middle[-1], donor[j])
        rebuilt = donor[:i] + left + middle[1:-1] + right + donor[j + 1:]
        assert rebuilt == record and len(rebuilt) == 192
        verify_path(donor, dimension)
        verify_path(rebuilt, dimension)
    print('All 131 indexed two-connector reconstructions reproduce the archived vertex order.')
    print('Verified the induced cube adjacency at every site of every donor and rebuilt path.')


if __name__ == '__main__':
    main()
