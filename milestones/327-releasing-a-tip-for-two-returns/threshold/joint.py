"""Choose a native crossing chart and an unrestricted opposite facet simultaneously."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

HERE = Path(__file__).resolve().parent
M = HERE.parents[1]
PREVIOUS = M / '326-rebuilding-two-connectors'
sys.path.insert(0, str(PREVIOUS))
from decisions import G, interval, read, rebuild, returns, save, short_cycles

BANK = PREVIOUS / 'geometry' / 'shortened.json'


def load_charts(offset, group, ids):
    catalogue = read(BANK)[str(offset)]
    records = []
    for index, case in enumerate(catalogue['cases']):
        if case['restores_89'] or (ids and index not in ids):
            continue
        if group == 'contact' and not case['other_contacts_at_released_tip']:
            continue
        if group == 'clear' and case['other_contacts_at_released_tip']:
            continue
        runs = [case['arm'], *case['other_native_runs']]
        native = set().union(*runs)
        for c in case['charts']:
            ports = set(c['ports'])
            ends = sum(1 if len(run) == 1 else 2 - len({run[0],run[-1]} & ports)
                       for run in runs)
            records.append((index, runs, native, ports, ends))
    if not records:
        raise ValueError('No native charts meet these filters')
    return records


def cut_cycle(f, far, optional, always, ring):
    sites = set(ring)
    assert len(sites) == len(ring)
    assert all(len(sites.intersection(interval.N[v])) == 2 for v in sites)
    assert all(v in always or v in optional if v < 256 else v - 256 in far for v in sites)
    f.clauses.append([-optional[v] for v in sorted(sites) if v in optional] +
                     [-far[v-256] for v in sorted(sites) if v >= 256])


def encode(records, minimum, colour, mirror=None):
    f = G.Formula()
    always = set.intersection(*(r[2] for r in records))
    possible = set.union(*(r[2] for r in records))
    dead = set.intersection(*(r[2] - r[3] for r in records))
    optional = {v:f.variable() for v in sorted(possible - always)}
    far = {v:f.variable() for v in range(256) if v not in dead}
    tips = {v:f.variable() for v in far}
    native_tips = [f.variable(), f.variable()]
    selectors = [f.variable() for _ in records]
    f.clauses.append(selectors)
    for selector, (_, _, native, ports, ends) in zip(selectors,records):
        for v,y in optional.items():
            f.clauses.append([-selector, y if v in native else -y])
        for v in sorted(native & far.keys()):
            f.clauses.append([-selector, far[v] if v in ports else -far[v]])
        for i,t in enumerate(native_tips):
            f.clauses.append([-selector, t if i < ends else -t])
        if mirror is not None:
            tip, released = mirror
            if set(interval.N[released][:8]).intersection(native) == {tip}:
                # Round 326 excludes the restored 89-edge arm at this length.
                f.clauses.append([-selector, -far[released] if tip in ports else far[released]])

    f.exactly(list(tips.values()) + native_tips, 2)
    for v,x in far.items():
        ns = [far[w] for w in interval.N[v][:8] if w in far]
        if v in optional:
            ns.append(optional[v])
        fixed = int(v in always)
        t = tips[v]
        f.clauses.append([-t,x])
        G.bounds(f,ns,1-fixed,2-fixed,[-x])
        G.bounds(f,ns,0,1-fixed,[-t])
        G.bounds(f,ns,2-fixed,len(ns),[-x,t])
    for q in (0,1):
        need = (minimum+1)//2 + int(minimum%2==0 and q==colour)
        need -= sum(v.bit_count()%2 == q for v in always)
        side = [z for v,z in optional.items() if v.bit_count()%2 == q]
        side.extend(z for v,z in far.items() if (v+256).bit_count()%2 == q)
        f.at_most([-z for z in side],len(side)-need)
    G.face_bounds(f,far)
    returns.face_four(f,far,always)
    pairs = sorted({(tuple(runs[0]),tuple(p)) for _,runs,_,_,_ in records
                    for p in runs[1:] if len(p)>=3})
    initial = sorted({tuple(r) for arm,p in pairs for r in short_cycles(list(arm),list(p))
                      if all(v<256 or v-256 in far for v in r)})
    for ring in initial:
        cut_cycle(f,far,optional,always,ring)
    return f,far,optional,always,selectors,len(initial)


def decide(args, colour, work, tools):
    records = load_charts(args.offset,args.group,args.cases)
    if args.mirror and args.minimum < 191:
        raise ValueError('The two-mirror transfer requires at least 191 edges')
    mirror = ((27,11) if args.offset == 0 else (8,0)) if args.mirror else None
    fixed = getattr(args,'fixed',False)
    if fixed:
        from decisions import encode as fixed_encode
        index,runs,always,_,_ = records[0]
        assert all(row[0]==index for row in records) and mirror is None
        f,far = fixed_encode(runs,args.minimum,colour)
        optional,selectors = {},[]
        initial = sorted({tuple(ring) for p in runs[1:] if len(p)>=3
                          for ring in short_cycles(runs[0],p)
                          if all(v<256 or v-256 in far for v in ring)})
        for ring in initial:
            cut_cycle(f,far,optional,always,ring)
        num_rings = len(initial)
    else:
        f,far,optional,always,selectors,num_rings = encode(records,args.minimum,colour,mirror)
    strengthened = 0
    if args.chart_faces:
        from chart_faces import add_chart_faces
        strengthened = add_chart_faces(f,far,records)
    row = dict(offset=args.offset,group=args.group,case_ids=sorted({r[0] for r in records}),
               charts=len(records),fixed_native=fixed,minimum=args.minimum,colour=colour,seed=args.seed,
               seconds=args.seconds,mirror_transfer=args.mirror,chart_faces=args.chart_faces,
               strengthened_faces=strengthened,initial_cycle_count=num_rings,cycle_cuts=[],
               bank_sha256=sha256(BANK.read_bytes()).hexdigest())
    cnf, trace = work/'joint.cnf', work/'raw.lrat'
    finish = monotonic()+args.seconds
    while monotonic()<finish:
        row['cnf_sha256'] = f.save(cnf)
        row['clauses'] = len(f.clauses)
        row['variables'] = f.count
        trace.unlink(missing_ok=True)
        try:
            result = subprocess.run([str(G.SOLVER),'-q',f'--seed={args.seed}','--lrat',
                                     '--no-binary',str(cnf),str(trace)],capture_output=True,
                                    timeout=max(.05,finish-monotonic()))
        except subprocess.TimeoutExpired:
            break
        if result.returncode == 20:
            assert b's UNSATISFIABLE' in result.stdout
            archive = rebuild.masks.p.joins.archive
            raw, spool, trim = work/'original.gz',work/'hints.bin',work/'trim.lrat'
            archive(trace,raw)
            subprocess.run([str(tools[1]),str(len(f.clauses)),str(raw),str(spool),str(trim)],
                           check=True,capture_output=True,timeout=90)
            proof = HERE/'proofs'/(row['cnf_sha256']+'.lrat.gz')
            proof.parent.mkdir(exist_ok=True)
            digest = archive(trim,proof)
            receipt = rebuild.masks.p.check_proof(cnf,proof,tools[0])
            return dict(row,status='excluded',proof=proof.name,raw_sha256=digest,replay=receipt)
        if result.returncode != 10:
            raise RuntimeError((result.returncode,result.stderr))
        values = {int(z) for line in result.stdout.splitlines() if line.startswith(b'v ')
                  for z in line.split()[1:]}
        if fixed:
            ports_in_model = {v for v in always if v in far and far[v] in values}
            chosen = next(i for i,r in enumerate(records) if r[3]==ports_in_model)
        else:
            chosen = next(i for i,s in enumerate(selectors) if s in values)
        index, runs, native, ports, _ = records[chosen]
        sites = native | {v+256 for v,x in far.items() if x in values}
        path,rings = interval.walk(sites)
        if rings:
            for ring in rings:
                cut_cycle(f,far,optional,always,ring)
                row['cycle_cuts'].append(ring)
            continue
        assert len(set(path)) == len(path) == len(sites) and len(path)-1 >= args.minimum
        assert all(((u^path[j]).bit_count()==1)==(j==i+1)
                   for i,u in enumerate(path) for j in range(i+1,len(path)))
        assert {min(a,b) for a,b in zip(path,path[1:]) if a^b==256} == ports
        label = sha256(','.join(map(str,path)).encode('ascii')).hexdigest()[:12]
        dest = f'witness-{len(path)-1}-{label}.json'
        save(HERE/dest,dict(edges=len(path)-1,vertices=path,native_runs=runs))
        return dict(row,status='witness',case=index,file=dest,edges=len(path)-1)
    return dict(row,status='open')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('minimum',type=int)
    parser.add_argument('--offset',type=int,choices=[0,1],default=0)
    parser.add_argument('--group',choices=['all','contact','clear'],default='all')
    parser.add_argument('--cases',type=int,nargs='+')
    parser.add_argument('--seconds',type=int,default=30)
    parser.add_argument('--seed',type=int,default=327)
    parser.add_argument('--colour',type=int,choices=[0,1])
    parser.add_argument('--mirror',action='store_true')
    parser.add_argument('--chart-faces',action='store_true')
    args = parser.parse_args()
    dest = HERE/'results.json'
    results = read(dest) if dest.exists() else []
    with TemporaryDirectory() as tmp:
        base = Path(tmp)
        checkers = rebuild.masks.compilers(base)
        for q in ([0] if args.minimum%2 else [0,1]):
            if args.colour is not None and args.colour != q:
                continue
            ans = decide(args,q,base,checkers)
            results.append(ans)
            save(dest,results)
            print(ans['offset'],ans['charts'],args.minimum,q,ans['status'],ans.get('edges',''),flush=True)
