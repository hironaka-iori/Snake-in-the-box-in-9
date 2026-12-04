"""Enumerate all compatible retained pieces after one outer-arm deletion."""
from itertools import combinations
from collections import Counter
from pathlib import Path
from hashlib import sha256
import json
import sys

HERE = Path(__file__).resolve().parent
M = HERE.parents[1]
sys.path.insert(0, str(M / "309-rebuilding-the-missing-face/transplant"))
from scan import donors


def survey(q, dimension):
    sites = {v: i for i, v in enumerate(q)}
    n = len(q)
    all_sites = (1 << n) - 1
    contacts = []
    holes = []
    private = [[] for v in q]
    for v in range(1 << dimension):
        nearby = [sites[y] for y in [v] + [v ^ (1 << a) for a in range(dimension)] if y in sites]
        contacts.append(sum(1 << i for i in nearby))
        if len(nearby) == 1:
            private[nearby[0]].append(v)
        if not nearby:
            holes.append(v)
    clean = []
    candidates = 0
    def examine(left_hole, right_hole, removed):
        nonlocal candidates
        difference = left_hole ^ right_hole
        for left, p in enumerate(q):
            right = sites.get(p ^ difference, -1)
            if right < left + 2 or left <= removed <= right:
                continue
            for hole in (left_hole, right_hole):
                shift = p ^ hole
                if shift.bit_count() < 2:
                    continue
                candidates += 1
                outside = all_sites ^ ((1 << right) - (1 << (left+1))) ^ (1 << removed)
                if all(not (contacts[q[i] ^ shift] & outside) for i in range(left,right+1)):
                    clean.append([left,right,shift,removed])
    for removed in range(1,n-1):
        for x,y in combinations(holes + private[removed],2):
            examine(x,y,removed)
    counts = Counter(len(group) for group in private[1:-1])
    return dict(holes=len(holes),private_neighbour_histogram=sorted(counts.items()),
                endpoint_candidates=candidates,clean=clean)


def reachable(q, dim, chart):
    left, right, shift, removed = chart
    fixed = {v for i,v in enumerate(q) if (i<=left or i>=right) and i!=removed}
    fixed.update(v^shift for v in q[left:right+1])
    result = []
    for a,b in ((q[left],q[left]^shift),(q[right]^shift,q[right]),(q[removed-1],q[removed+1])):
        allowed = {v for v in range(1<<dim) if v not in fixed and
                   all((v^w).bit_count()>1 for w in fixed-{a,b})}
        allowed.add(b)
        queue = [a]
        visited = {a}
        while queue:
            v = queue.pop()
            for axis in range(dim):
                w = v ^ (1<<axis)
                if w in allowed and w not in visited:
                    visited.add(w)
                    queue.append(w)
        result.append(b in visited)
    return result


if __name__ == "__main__":
    bank = sys.argv[1]
    dim, paths = donors(bank)
    report = [survey(q,dim) for q in paths]
    result = dict(bank=bank,dimension=dim,sources=len(paths),
                  sequence_sha256=sha256(bytes(json.dumps(paths,separators=(',',':')),'ascii')).hexdigest(),
                  endpoint_candidates=sum(r['endpoint_candidates'] for r in report),
                  clean_layouts=sum(len(r['clean']) for r in report),rows=report)
    (HERE / (bank+'.json')).write_text(json.dumps(result,separators=(',',':'))+'\n',encoding='ascii')
    if result['clean_layouts']:
        remaining = [dict(donor=i, layout=chart, reachable=reachable(paths[i],dim,chart))
                     for i,row in enumerate(report) for chart in row['clean']]
        (HERE/(bank+'-remaining.json')).write_text(json.dumps(remaining)+'\n',encoding='ascii')
    print(bank,len(paths),result['endpoint_candidates'],result['clean_layouts'])
