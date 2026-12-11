"""Explore native occupations under one-site replacements in either designated return."""
import argparse
from collections import Counter
import gzip
from itertools import groupby
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
CATALOGUE = HERE.parent / 'catalogue.json'
N = [sum(1 << (v ^ (1 << b)) for b in range(8)) for v in range(256)]
ALL = (1 << 256) - 1


def mask(vertices):
    return sum(1 << v for v in vertices)


def vertices(bits):
    while bits:
        b = bits & -bits
        yield b.bit_length() - 1
        bits ^= b


def closed(bits):
    result = bits
    for v in vertices(bits):
        result |= N[v]
    return result


def neighbours(path, available):
    support = mask(path)
    for j,u in enumerate(path):
        remain = support ^ (1 << u)
        if j == 0 or j == len(path)-1:
            fragment = path[1:] if j == 0 else path[:-1]
            for tip in (fragment[0],fragment[-1]):
                for x in vertices(N[tip] & available):
                    if N[x] & remain != 1 << tip:
                        continue
                    new = (x,) + fragment if tip == fragment[0] else fragment + (x,)
                    yield u,x,new
        else:
            left, right = path[:j],path[j+1:]
            for a in sorted({left[0],left[-1]}):
                for b in sorted({right[0],right[-1]}):
                    endpoints = (1 << a) | (1 << b)
                    for x in vertices(N[a] & N[b] & available):
                        if N[x] & remain != endpoints:
                            continue
                        before = left if a == left[-1] else left[::-1]
                        after = right if b == right[0] else right[::-1]
                        yield u,x,before + (x,) + after


def ports(p):
    return sorted((p[0],p[-1]))


def ordered_run(support):
    site_mask = mask(support)
    ends = sorted(v for v in support if (N[v] & site_mask).bit_count()==1)
    assert len(ends)==2
    seq = [ends[0]]
    previous = 0
    while seq[-1] != ends[1]:
        following = (N[seq[-1]] & site_mask) & ~previous
        assert following and not following & (following-1)
        previous = 1 << seq[-1]
        seq.append(following.bit_length()-1)
    assert len(seq)==len(support)
    return seq


def reconstruct(data, index):
    """Return an ordered native run for each original alternating run index."""
    root = {int(k):list(v) for k,v in data['root_native_runs'].items()}
    edits = []
    while index:
        row = data['states'][index]
        edits.append(row)
        index = row['parent']
    supports = {i:set(r) for i,r in root.items()}
    for row in reversed(edits):
        sites = supports[row['run_index']]
        sites.remove(row['removed'])
        sites.add(row['added'])
    return {i:root[i] if s==set(root[i]) else ordered_run(s) for i,s in supports.items()}


def explore(label, original, maximum_states, maximum_depth):
    path = original['ordered_vertices']
    slices = [list(g) for _,g in groupby(path,lambda v:v>>8)]
    native = {i:r for i,r in enumerate(slices) if r[0]<256}
    marked = original['marked_run']
    movable = [i for i in native if i!=marked and 0<i<len(slices)-1]
    assert len(movable) == 2
    initial = tuple(tuple(native[i]) for i in movable)
    assert len(initial[0]) != len(initial[1])
    fixed = mask(v for i,p in native.items() if i not in movable for v in p)
    avoid_fixed = closed(fixed)
    root = fixed | mask(initial[0]) | mask(initial[1])
    far = mask(v-256 for v in path if v>=256)
    def state(p):
        return dict(ports=[ports(q) for q in p],
                    forced_far_additions=[v+256 for v in vertices(mask(v for q in p for v in (q[0],q[-1])) & ~far)],
                    forced_far_deletions=[v+256 for v in vertices(mask(v for q in p for v in q[1:-1]) & far)])
    states = [dict(parent=None,depth=0,**state(initial))]
    walks = [initial]
    keys = [root]
    indices = {root:0}
    layer = [0]
    depth = 0
    closure = False
    while True:
        following = []
        limit = None
        for parent in layer:
            p = walks[parent]
            for j,run in enumerate(p):
                available = ALL & ~(keys[parent] | avoid_fixed | closed(mask(p[1-j])))
                for u,x,new in neighbours(run,available):
                    key = keys[parent] ^ (1 << u) ^ (1 << x)
                    if key in indices:
                        continue
                    if depth == maximum_depth:
                        limit = 'depth'
                        break
                    if len(states) >= maximum_states:
                        limit = 'state count'
                        break
                    index = len(states)
                    indices[key] = index
                    paths = (new,p[1]) if j==0 else (p[0],new)
                    walks.append(paths)
                    keys.append(key)
                    states.append(dict(parent=parent,depth=depth+1,run_index=movable[j],
                                       removed=u,added=x,**state(paths)))
                    following.append(index)
                if limit:
                    break
            if limit:
                break
        if limit or not following:
            closure = not limit
            break
        layer = following
        depth += 1
    root_moves = {(row['run_index'],row['removed'],row['added']) for row in states
                  if row['depth']==1 and row['ports']!=states[0]['ports']}
    assert root_moves=={(r['run_index'],r['removed'],r['added']) for r in original['moves']}
    data = dict(seed=label,root_native_runs=native,movable_runs=movable,marked_run=marked,
                reached_closure=closure,stop=limit,complete_through_depth=depth,
                by_depth=dict(sorted(Counter(r['depth'] for r in states).items())),states=states)
    for i,row in enumerate(states):
        result = reconstruct(data,i)
        assert mask(v for q in result.values() for v in q)==keys[i]
        assert [ports(result[j]) for j in movable]==row['ports']
        assert all(len(result[j])==len(native[j]) for j in movable)
    return data


if __name__=='__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--max-states',type=int,default=5000)
    parser.add_argument('--max-depth',type=int,default=3)
    parser.add_argument('--seeds',nargs='+',default=['near190-any','records-any'])
    args = parser.parse_args()
    originals = json.loads(CATALOGUE.read_bytes())
    for k in args.seeds:
        saved = explore(k,originals[k],args.max_states,args.max_depth)
        dest = HERE/(k+'.json.gz')
        dest.write_bytes(gzip.compress((json.dumps(saved,separators=(',',':'))+'\n').encode(),mtime=0))
        print(k,saved['by_depth'],saved['stop'],flush=True)
