"""Enumerate small-cube examples and obstructions for extension around a crossing."""
from collections import Counter
from pathlib import Path
import json


def valid(path):
    return len(set(path)) == len(path) and all(
        ((v ^ path[j]).bit_count() == 1) == (j == i+1)
        for i,v in enumerate(path) for j in range(i+1,len(path)))


def census(d):
    n = 1 << d
    half = n // 2
    adj = [{v ^ (1 << i) for i in range(d)} for v in range(n)]
    maximum = {}
    examples = {}
    counts = Counter()
    residuals = []

    def record(path):
        if len(path)>1 and path[0] > path[-1]:
            return
        sites = set(path)
        native = frozenset(v for v in sites if v < half)
        if len(path) > len(maximum.get(native,[])):
            maximum[native] = path.copy()
        # Label the marked native tip 0 and the prospective native extension 1.
        if 0 not in native or 1 in native or (adj[1] & native) != {0} or len(adj[0] & native) != 1:
            return
        left, right = half in sites, (half+1) in sites
        if not left:
            p = path if path[0]==0 else path[::-1]
            assert p[0]==0
        if not left and not right:
            label, q = '00', [1]+p
        elif left and right:
            label, q = '11', [1 if v==half else v for v in path]
        elif right:
            j = p.index(half+1)
            label, q = '01', p[:j-1][::-1]+[1]+p[j:]
        elif path[0]==half or path[-1]==half:
            label, q = '10-end', [1 if v==half else v for v in path]
        else:
            label = '10-interior'
            residuals.append((native,path.copy()))
            q = None
        counts[label] += 1
        if q is not None:
            assert valid(q) and {v for v in q if v<half} == native|{1}
            assert len(q) == len(path)+(label=='00')
            if label not in examples or len(path)>len(examples[label]['old']):
                examples[label] = dict(old=path.copy(),new=q)

    def walk(path, remaining):
        record(path)
        tip = path[-1]
        for w in sorted(adj[tip] & remaining):
            walk(path+[w], remaining-adj[tip])

    for v in range(n):
        walk([v],set(range(n))-{v})
    for native,p in residuals:
        q = maximum[native|{1}]
        if len(q) < len(p):
            counts['10-interior-strict-loss'] += 1
            difference = len(p)-len(q)
            if difference > examples.get('strict-loss',{}).get('loss',0):
                examples['strict-loss'] = dict(native=sorted(native),old=p,new=q,loss=difference)
    return dict(dimension=d,labelled_paths=dict(counts),examples=examples)


if __name__ == '__main__':
    out = [census(d) for d in (3,4)]
    Path(__file__).with_name('small-squares.json').write_text(
        json.dumps(out,indent=2)+'\n',encoding='ascii',newline='\n')
    print([(r['dimension'],r['labelled_paths']) for r in out])
