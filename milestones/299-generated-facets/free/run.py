"""Find or exclude unrestricted opposite-facet completions of generated forests."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

HERE = Path(__file__).resolve().parent
MILESTONES = HERE.parent.parent
OLD = MILESTONES / '298-facet-reconstruction'
EARLIER = MILESTONES / '297-bridge-48'
sys.path.insert(0, str(OLD / 'join'))
from corpus import frame
from patch_audit import CSC, valid


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def catalogue(file):
    data = json.loads(file.read_bytes())
    parent_file = file.parent / data['source_parent_file']
    parents = [row['path'] for row in json.loads(parent_file.read_bytes())['distinct_snakes']]
    used = set()
    cases = []
    for i, row in enumerate(data['new_classes']):
        p, a, s = row['sources'][0]
        q = parents[p]
        if p not in used:
            valid(q, 9)
            used.add(p)
        bit = 1 << a
        runs = []
        start = True
        for v in q:
            if v >> a & 1 != s:
                start = True
                continue
            if start:
                runs.append([])
                start = False
            runs[-1].append((v & (bit-1)) | ((v >> (a+1)) << a))
        assert frame(runs) == bytes(row['points'])
        # Many isolated vertices consume the available endpoints. The native
        # solver can then infer many compulsory crossings in its first step.
        singles = sum(len(r) == 1 for r in runs)
        fixed = len(row['points'])
        cases.append(dict(i=i, p=p, a=a, s=s, fixed=fixed, singles=singles,
                          components=len(runs), occurrences=len(row['sources'])))
    assert len({bytes(r['points']) for r in data['new_classes']}) == len(cases)
    return cases, parents, parent_file


def verify(path, source, axis, side, target):
    valid(path, 9)
    fixed = lambda p: {v for v in p if v >> axis & 1 == side}
    assert len(path) > target and fixed(path) == fixed(source)


def replay(rows, parents, cases, work, checker, target, out):
    treefile = work / 'trees'
    paths = work / 'parents'
    paths.write_text(''.join(' '.join(map(str, q))+'\n' for q in parents), encoding='ascii')
    with treefile.open('w', encoding='ascii') as f:
        for i, r in sorted(rows.items()):
            c = cases[i]
            assert r['target'] == target and r['source'] == [c['p'], c['a'], c['s']]
            if r['status'] == 'witness':
                verify(r['path'], parents[c['p']], c['a'], c['s'], target)
            if r['status'] == 'excluded':
                bit = 1 << c['a']
                print(c['p'], 9, bit, (1-c['s'])*bit, target, r['tree'], i, file=f)
    count, nodes, propagated, early = map(int,subprocess.check_output([checker, paths, treefile], text=True).split())
    closed = [r for r in rows.values() if r['status']=='excluded']
    assert count == len(closed) and nodes == sum(r['nodes'] for r in closed)
    return dict(ledger_sha256=digest(out), statuses=dict(Counter(r['status'] for r in rows.values())),
                checked_exclusions=count, checked_tree_nodes=nodes, propagated_nodes=propagated,
                earlier_contradictions=early, occupied_facet_classes=len(cases))


def main(args):
    source = Path(args.catalogue).resolve() if args.catalogue else OLD/'join/descent.json'
    cases, parents, parent_file = catalogue(source)
    order = sorted(cases, key=lambda c: (-c['singles'], -c['components'], -c['occurrences'], -c['fixed'], c['i']))
    if args.ids:
        ids = set(map(int, args.ids.split(',')))
        order = [c for c in order if c['i'] in ids]
    out = HERE / (args.output or f'free-{args.target}.jsonl')
    rows = {r['id']:r for r in map(json.loads, out.read_bytes().splitlines())} if out.exists() else {}
    with TemporaryDirectory(prefix='free299-') as tmp:
        work = Path(tmp)
        exe = work / 'solve.exe'; checker = work / 'audit.exe'
        for src, dest in ((OLD / 'endpoint/EndpointSearch.cs', exe), (EARLIER / 'patch_audit.cs', checker)):
            subprocess.run([CSC, '/nologo', '/optimize+', '/out:'+str(dest), src], check=True)
        deadline = monotonic() + args.seconds
        if not args.audit:
            for limit in map(int, args.nodes.split(',')):
                if monotonic() >= deadline: break
                batch = [c for c in order if c['i'] not in rows or
                         (rows[c['i']]['status'] == 'open' and rows[c['i']]['limit'] < limit)]
                job = work / 'jobs'
                with job.open('w',encoding='ascii') as f:
                    for c in batch:
                        print(c['i'],9,c['a'],c['s'],args.target,limit,','.join(map(str,parents[c['p']])),file=f)
                with out.open('a',encoding='utf8') as f, subprocess.Popen([exe,job], stdout=subprocess.PIPE,text=True) as proc:
                    for line in proc.stdout:
                        a,code,n,payload = line.split(); i=int(a); c=cases[i]
                        status={'0':'open','-1':'excluded','1':'witness'}[code]
                        r=dict(id=i,target=args.target,source=[c['p'],c['a'],c['s']],status=status,limit=limit,nodes=int(n))
                        if status=='excluded':r['tree']=payload
                        if status=='witness':
                            q=list(map(int,payload.split(','))); verify(q,parents[c['p']],c['a'],c['s'],args.target)
                            r['path']=q; r['length']=len(q)-1
                        rows[i]=r
                        print(json.dumps(r,separators=(',',':')),file=f,flush=True)
                        if monotonic()>=deadline or (status=='witness' and args.target>=192):
                            if proc.poll() is None: proc.terminate()
                            break
                    else:
                        if proc.wait():raise RuntimeError('Native facet search failed')
                print(limit,dict(Counter(r['status'] for r in rows.values())),flush=True)
                if any(r['status']=='witness' for r in rows.values()) and args.target>=192:break
        result=replay(rows,parents,cases,work,checker,args.target,out)
        result.update(source_sha256=digest(source),parent_sha256=digest(parent_file),target=args.target)
        out.with_name(out.stem+'-audit.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
        print(result,flush=True)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--catalogue');ap.add_argument('--ids');ap.add_argument('--output')
    ap.add_argument('--target',type=int,default=192);ap.add_argument('--audit',action='store_true')
    ap.add_argument('--seconds',type=int,default=48);ap.add_argument('--nodes',default='30,150,800,4000,16000')
    main(ap.parse_args())
