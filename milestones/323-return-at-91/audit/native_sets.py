"""Audit native-facet occupancies by directly enumerating subsets of spare sites."""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
M = HERE.parents[1]
N = [{v ^ (1 << k) for k in range(8)} for v in range(256)]


def read(path):
    return json.loads(path.read_bytes())


def subsets(values):
    for count in range(len(values) + 1):
        yield from map(set, combinations(sorted(values), count))


def ordered_components(selected):
    degree = {v: len(N[v] & selected) for v in selected}
    if max(degree.values()) > 2:
        return []
    remaining = set(selected)
    parts = []
    for tip in sorted(v for v in selected if degree[v] <= 1):
        if tip not in remaining:
            continue
        chain = [tip]
        remaining.remove(tip)
        for v in chain:
            nxt = remaining & N[v]
            if nxt:
                w, = nxt
                chain.append(w)
                remaining.remove(w)
        parts.append(tuple(chain))
    return parts if not remaining else []


@lru_cache(None)
def shape(p):
    def key(sites):
        mapping = {}
        return bytes(mapping.setdefault(u ^ v, len(mapping)) for u, v in zip(sites, sites[1:]))
    return min(key(p), key(p[::-1]))


def native_key(main, other, contacts=()):
    def norm(q):
        bits = tuple(dict.fromkeys(v ^ w for v, w in zip(q, q[1:])))
        assert len(bits) == 8
        def code(v):
            return sum(1 << j for j, mask in enumerate(bits) if (q[0] ^ v) & mask)
        return (tuple(map(code, q)), tuple(sorted(map(code, other))), tuple(sorted(map(code, contacts))))
    return min(norm(main), norm(main[::-1]))


def main():
    donors = {r['donor_index']: r['path'] for r in
              read(M/'248-rooted-arm-capacity/parents.json')['rows'] if r['donor_index'] in (30,49,59,69,73)}
    inherited = {shape(tuple(p[i:i+93])) for p in donors.values() for i in range(len(p)-92)}
    old = [tuple(r['middle']) for r in read(M/'282-eight-dimensional-middle-in-the-full-cube/geometry.json').values()]
    old.append(tuple(read(M/'284-unrestricted-93-edge-middle/decisions.json')['central-91']['core']))
    @lru_cache(None)
    def transfer(q):
        return (any(shape(q[i:i+93]) in inherited for i in range(len(q)-92))
                or any(shape(q[i:i+len(old_p)]) == shape(old_p) for old_p in old
                       for i in range(len(q)-len(old_p)+1)))
    report = {}
    geometries = {}
    for d,q in donors.items():
        for i in range(len(q)-91):
            label = f'{d}-{i}-91'
            p = q[i:i+92]
            body = set(p)
            interior = set(p[1:-1])
            ends = {p[0],p[-1]}
            optional = {v for v in range(256) if v not in body and
                        not N[v] & interior and len(N[v] & ends) <= 1}
            row = dict(optional=sorted(optional), subsets=1 << len(optional), occupancies={})
            for extra in subsets(optional):
                vertices = body | extra
                parts = ordered_components(vertices)
                if not parts:continue
                central, = [c for c in parts if p[0] in c]
                others = [c for c in parts if c!=central]
                if not any(len(c)>=3 for c in others) or transfer(central):continue
                tips = {u for c in parts for u in (c[0], c[-1])}
                for ports in subsets(tips):
                    if any(not ports.intersection(c) for c in parts):continue
                    if any(N[v]&ports for v in ports):continue
                    if not any(len(c)>=3 and {c[0],c[-1]}<=ports for c in others):continue
                    endpoints = {v for v in tips if len(N[v]&vertices) + (v in ports) == 1}
                    if len(endpoints)>2:continue
                    main, other, contacts = native_key(central,vertices-set(central),ports)
                    h=sha256(bytes(sorted(main+other))).hexdigest()[:24]
                    if h not in geometries:
                        geometries[h]=dict(native=sorted(main+other),main_edges=len(main)-1,
                            extra=list(other),component_sizes=sorted(map(len,others)),windows=[])
                    assert geometries[h]['native']==sorted(main+other)
                    if label not in geometries[h]['windows']:geometries[h]['windows'].append(label)
                    colour={v.bit_count()%2 for v in endpoints}
                    row['occupancies'].setdefault(h,[]).append(dict(ports=sorted(ports),native_ends=sorted(endpoints),
                        canonical_ports=list(contacts), other=sorted(vertices-set(central)),
                        possible_192_colours=sorted(colour or {0,1}) if len(colour)<=1 else []))
            report[label]=row
    compact=dict(windows=len(report), native_subsets=sum(r['subsets'] for r in report.values()),
        windows_with_returns=sum(bool(r['occupancies']) for r in report.values()),
        inequivalent_occupancies=len(geometries),
        chart_count=sum(len(rows) for r in report.values() for rows in r['occupancies'].values()),
        component_spectra=dict(Counter(str(s['component_sizes']) for s in geometries.values())))
    (HERE/'native-subsets.json').write_text(json.dumps(dict(summary=compact,geometries=geometries,windows=report),
        separators=(',',':'))+'\n',encoding='utf8')
    print(compact)
    print('donor 59 final:',len(report['59-5-91']['occupancies']))


if __name__=='__main__':
    main()
