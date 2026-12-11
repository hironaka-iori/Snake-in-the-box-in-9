"""Catalogue the two 88-edge subwindows, and realise every listed native chart."""
from collections import Counter, deque
from itertools import permutations, product
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
M = HERE.parents[1]
sys.path.insert(0, str(M / '322-shortening-the-retained-arm' / 'audit'))
from native_return_families import N, chart_key, charts, pieces, runs


def neighbourhood(sites):
    return set(sites).union(*(N[v] for v in sites))


def join(start, stop, allowed):
    queue = deque([start])
    previous = {start: None}
    while queue:
        v = queue.popleft()
        if v == stop:
            path = []
            while v is not None:
                path.append(v)
                v = previous[v]
            return path[::-1]
        for w in sorted(N[v] & allowed):
            if w not in previous:
                previous[w] = v
                queue.append(w)
    return None


def realise(native_runs, ports):
    native = set().union(*native_runs)
    for tail in permutations(range(len(native_runs))):
        if tail[0] > tail[-1]:
            continue
        for reverse in product((False, True), repeat=len(tail)):
            ordered = [native_runs[i][::-1] if direction else native_runs[i]
                       for i, direction in zip(tail, reverse)]
            links = [(p[-1], q[0]) for p, q in zip(ordered, ordered[1:])]
            if any(a not in ports or b not in ports for a, b in links):
                continue
            left, right = ordered[0], ordered[-1]
            stubs = [p[k] for p, k in ((left, 0), (right, -1)) if len(p) > 1 and p[k] in ports]
            if {v for pair in links for v in pair} | set(stubs) != ports:
                continue
            if any(len(p) == 1 for p in ordered[1:-1]):
                continue
            for priority in permutations(range(len(links))):
                bridges = {}
                blocked = set()
                for i in priority:
                    a, b = links[i]
                    allowed = (set(range(256)) - native | {a, b}) - blocked - neighbourhood(ports - {a, b})
                    if not {a, b} <= allowed:
                        break
                    path = join(a, b, allowed)
                    if path is None:
                        break
                    bridges[i] = path
                    blocked.update(neighbourhood(path))
                if len(bridges) != len(links):
                    continue
                start = [256 + left[0]] if len(left) > 1 and left[0] in ports else []
                seq = start + list(left)
                for i, p in enumerate(ordered[1:]):
                    seq.extend(v + 256 for v in bridges[i])
                    seq.extend(p)
                if len(right) > 1 and right[-1] in ports:
                    seq.append(256 + right[-1])
                assert len(set(seq)) == len(seq)
                assert all(((u ^ seq[j]).bit_count() == 1) == (j == k + 1)
                           for k, u in enumerate(seq) for j in range(k + 1, len(seq)))
                assert {v for v in seq if v < 256} == native
                assert {min(u,v) for u,v in zip(seq,seq[1:]) if u ^ v == 256} == ports
                return seq
    return None


def enumerate_window(core):
    records = {}
    for r in runs(tuple(core)):
        for chart in charts(r, False):
            parts = pieces(set(chart['other']))
            ports = set(chart['ports'])
            returns = [p for p in parts if len(p) >= 3 and {p[0], p[-1]} <= ports]
            if len(returns) < 2:
                continue
            k = (tuple(r), tuple(chart['other']))
            row = records.setdefault(k, dict(arm=list(r), other_native_runs=parts, charts=[]))
            p = realise([r, *parts], ports)
            row['charts'].append(dict(ports=sorted(ports), vertices=p))
    return list(records.values())


def key(row, chart):
    return chart_key(dict(run=row['arm'], other=sum(row['other_native_runs'], []), ports=chart['ports']))


if __name__ == '__main__':
    donors = json.loads((M / '248-rooted-arm-capacity' / 'parents.json').read_bytes())['rows']
    donor = next(r['path'] for r in donors if r['donor_index'] == 59)
    old = enumerate_window(donor[:90])
    old_keys = {key(r, c) for r in old for c in r['charts']}
    out = {}
    for offset in (0, 1):
        release = donor[89 if offset == 0 else 0]
        core = donor[offset:offset+89]
        tip = core[-1] if offset == 0 else core[0]
        rows = enumerate_window(core)
        for row in rows:
            native = set(row['arm']).union(*row['other_native_runs'])
            inherited = [key(row, ch) in old_keys for ch in row['charts']]
            assert len(set(inherited)) == 1
            row['restores_89'] = inherited[0]
            assert inherited[0] == (release in native)
            row['other_contacts_at_released_tip'] = sorted((N[release] & native) - {tip})
        counts = Counter(('inherited' if r['restores_89'] else
                          'native_obstruction' if r['other_contacts_at_released_tip'] else 'mirror_rule')
                         for r in rows)
        charts_total = sum(len(r['charts']) for r in rows)
        successes = sum(c['vertices'] is not None for r in rows for c in r['charts'])
        out[str(offset)] = dict(released=release, tip=tip, native_counts=counts, sets=len(rows),
                                charts=charts_total, chart_witnesses=successes, cases=rows)
        print(offset, counts, charts_total, successes)
    (HERE / 'shortened.json').write_text(json.dumps(out,separators=(',',':'))+'\n',
                                         encoding='utf-8', newline='\n')
