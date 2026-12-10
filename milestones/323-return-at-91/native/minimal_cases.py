"""Reduce longer returns to minimal spans with at most 98 opposite-facet edges."""
from collections import Counter
from hashlib import sha256
from geometry import HERE, pieces, read, save
from native_return_families import chart_key


def cases(geometry):
    rows = {}
    for window, data in geometry['windows'].items():
        for ident in data['masks']:
            whole = geometry['masks'][ident]
            run = whole['run']
            returned, = [p for p in pieces(set(whole['other'])) if len(p) >= 3]
            # Deleting singleton endpoints may free an isometry interchanging
            # the main tips. Recover the canonical two-component occupancy.
            a, extra, _ = chart_key(dict(run=run, other=returned, ports=[]))
            key = sha256(bytes(sorted(a+extra))).hexdigest()[:24]
            core = geometry['masks'][key]
            assert window in core['windows'] and set(core['other']) == set(extra)
            a = core['run']
            r, = pieces(set(extra))
            row = rows.setdefault(key, dict(run=a, returned=r, windows=[], cases={}))
            if window not in row['windows']:
                row['windows'].append(window)
            # u and v are the two ends of the long opposite-facet bridge.
            # The full endpoints are the other main tip and the far copy of
            # the other returning tip. Parity also fixes the even majority.
            base = len(a) + len(r) + 1
            for m in range(193-base, 99):
                target = base + m
                for u, native_tip in ((a[0], a[-1]), (a[-1], a[0])):
                    for v in (r[0], r[-1]):
                        if (u ^ v).bit_count() % 2 != m % 2:
                            continue
                        q = 0 if target % 2 else native_tip.bit_count() % 2
                        case = row['cases'].setdefault(f'{target}-{q}',
                            dict(target=target, majority=q, bridge=m, orientations=[]))
                        if [u,v] not in case['orientations']:
                            case['orientations'].append([u,v])
    return rows


if __name__ == '__main__':
    data = cases(read(HERE/'geometry-91.json'))
    save(HERE/'minimal-candidates.json', data)
    print('masks',len(data),'targets',dict(sorted(Counter(c['target']
        for row in data.values() for c in row['cases'].values()).items())))
