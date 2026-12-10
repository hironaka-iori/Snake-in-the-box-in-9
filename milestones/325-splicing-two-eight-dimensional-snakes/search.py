"""Exhaustive two-facet placements and arbitrary deletions at a length threshold."""
import argparse
from collections import Counter
from datetime import datetime, timedelta, timezone
import gzip
from hashlib import sha256
from itertools import combinations_with_replacement, permutations, islice
from itertools import combinations
import json
from math import factorial
import os
from pathlib import Path
import subprocess
from tempfile import gettempdir, TemporaryDirectory

HERE = Path(__file__).resolve().parent
M = HERE.parent
NATIVE = HERE/'splice.cpp'


def read(path):
    return json.loads(path.read_bytes())


def save(path, value):
    staged = path.with_suffix('.part')
    staged.write_text(json.dumps(value,separators=(',',':'))+'\n',encoding='utf-8',newline='\n')
    staged.replace(path)


def word(path):
    def oriented(p):
        axes = {}
        return bytes(axes.setdefault(x ^ y, len(axes)) for x,y in zip(p,p[1:]))
    return min(oriented(path),oriented(path[::-1]))


def decode(w):
    sites = [0]
    for b in w:
        sites.append(sites[-1] ^ (1<<b))
    return sites


def checked(path, dim):
    assert all(0 <= v < 1<<dim for v in path) and len(path)==len(set(path))
    assert all(((a ^ path[j]).bit_count()==1) == (j==i+1)
               for i,a in enumerate(path) for j in range(i+1,len(path)))


def audit_moments(hist,p,q,dim):
    distances=lambda sites:Counter((a^b).bit_count() for a,b in combinations(sites,2))
    lhs=distances(p);rhs=distances(q)
    first=sum(int(i)*n for i,n in hist.items())
    second=sum(int(i)*(int(i)-1)//2*n for i,n in hist.items())
    assert first==factorial(dim)*len(p)*len(q)
    assert second==sum(2*factorial(k)*factorial(dim-k)*lhs[k]*rhs[k] for k in lhs)
    return dict(sum_of_intersections=first,sum_of_unordered_intersection_pairs=second)


def banks():
    names = {}
    order = {}
    def enter(label, p):
        key = word(p).hex()
        if key not in order:
            order[key] = label
        names[label] = key

    orig = read(M/'248-rooted-arm-capacity/parents.json')['rows']
    for r in orig:
        enter(f"donor-{r['donor_index']}", r['path'])
    carlson = names['donor-20']
    for k, _ in json.loads(gzip.decompress((M/'267-fixed-arm-extensions/donor-paths.json.gz').read_bytes())):
        if len(k)>=192:
            p = decode(bytes.fromhex(k));enter('R267-'+k[:16]+'-'+sha256(bytes(p)).hexdigest()[:14],p)
    for k,r in read(M/'276-partners-of-optimal-arms/input-arms.json')['classification'].items():
        p = r['path'];enter('R276-'+sha256(bytes(p)).hexdigest()[:14],p)
    for k,r in read(M/'270-optimal-seven-dimensional-arms/q8-primer-arms.json').items():
        p = decode(bytes.fromhex(k));enter('R270-'+sha256(bytes(p)).hexdigest()[:14],p)
    without_carlson = sorted((k for k in order if k!=carlson and len(k)>=192),
        key=lambda k:(not order[k].startswith('donor-'),-len(k),order[k]))
    bank = {order[k]:decode(bytes.fromhex(k)) for k in order}
    seven = read(M/'270-optimal-seven-dimensional-arms/palani-q7.json')['paths']
    representatives = {word(r['q7_parent']).hex():label for label,r in reversed(list(seven.items()))}
    assert len(representatives)==6
    for k,label in representatives.items():
        bank[label]=decode(bytes.fromhex(k))
    control = read(M/'246-eight-dimensional-parents/comparison.json')['one_crossing_pairs'][0]
    bank['record-0-long']=control['long'];bank['record-0-short']=control['short']
    pairs = dict(control=[('record-0-long','record-0-short')], self=[(order[carlson],order[carlson])],
                 rare=[(order[carlson],order[carlson])],
                 wide=[(order[carlson],order[k]) for k in without_carlson],
                 seven=list(combinations_with_replacement(sorted(representatives.values()),2)))
    return bank,pairs


def compiler():
    digest = sha256(NATIVE.read_bytes()).hexdigest()
    cache = Path(gettempdir()) / ('q9-splice325-'+digest[:22]);cache.mkdir(exist_ok=True)
    exe = cache/'splice.exe'
    if not exe.is_file():
        setup = Path('C:/Program Files/Microsoft Visual Studio/2022/Community/VC/Auxiliary/Build/vcvars64.bat')
        cmd = cache/'build.cmd'
        cmd.write_text(f'@echo off\ncall "{setup}" >nul\nif errorlevel 1 exit /b 1\n'
            f'cl /nologo /O2 /EHsc /std:c++17 /Fe:splice.exe "{NATIVE}"\n',encoding='ascii')
        subprocess.run(['cmd.exe','/d','/c',str(cmd)],cwd=cache,check=True,timeout=80)
    return exe,digest


def decode_frame(parts, a, b, dimension):
    rank, shift, n, *path = map(int,parts)
    permutation = next(islice(permutations(range(dimension)),rank,None))
    placed = [shift ^ sum(1<<permutation[i] for i in range(dimension) if v>>i&1) for v in b]
    checked(path,dimension+1)
    cube = 1<<dimension
    sites = set(path)
    assert len(path)==n and sites <= set(a)|{v+cube for v in placed}
    return dict(edges=n-1,vertices=path,permutation=permutation,translation=shift,
                hole_positions_a=[i for i,v in enumerate(a) if v not in sites],
                hole_positions_b=[i for i,v in enumerate(placed) if v+cube not in sites],
                full_overlap=len(set(a)&set(placed)),
                crossings=sum((p^q)==cube for p,q in zip(path,path[1:])))


def optimise(args):
    best=98
    while True:
        now=datetime.now(timezone.utc).strftime('%H:%M:%S')
        results=[]
        for dest in [*HERE.glob('rare*-results.json'),HERE/'self-results.json']:
            if dest.exists():results.extend(read(dest)['cases'].values())
        positive=[(r['witness']['edges'],r['target']) for r in results if 'witness' in r]
        if positive:best,attaining_target=max(positive)
        else:attaining_target=None
        completed=[r['target'] for r in results if r['target']!=100 and r['rank_end']==40320 and not r['successful_frames']]
        ceiling=min(completed)-1 if completed else 197
        assert best<=ceiling
        save(HERE/'self-bracket.json',dict(lower=best,upper=ceiling,attaining_target=attaining_target,
            first_excluded_target=min(completed) if completed else None,exact=best==ceiling))
        if best==ceiling or args.until and now>=args.until:return
        # Begin nearer the certified upper bound. Sparse high thresholds make
        # a fast first decision, while a positive branch gives a new lower bound.
        target=max(best+1,(best+2*ceiling+1)//3)
        options=vars(args).copy();options.update(family='self',targets=[target],stop_at_witness=True)
        main(argparse.Namespace(**options))


def campaign(args):
    end=datetime.strptime(args.until,'%H:%M:%S')
    def part(family,targets,reserve,stride,stop=None):
        options=vars(args).copy()
        cutoff=(end-timedelta(seconds=reserve)).strftime('%H:%M:%S')
        options.update(family=family,targets=targets,until=cutoff,stride=stride,stop=stop,stop_at_witness=True)
        main(argparse.Namespace(**options))
    part('seven',[98,97,96,95,94,93,92,91,90,89,88,87,86],630,5040)
    part('wide',[192],630,40320,14)
    if (HERE/'longer-snake.json').exists():return
    part('optimise',[],240,630)
    part('wide',[192],60,40320)
    if (HERE/'longer-snake.json').exists():return
    part('optimise',[],0,630)
    part('wide',[192],0,40320)


def main(args):
    if args.until and datetime.now(timezone.utc).strftime('%H:%M:%S')>=args.until:
        return
    if args.family=='optimise':
        optimise(args);return
    if args.family=='campaign':
        campaign(args);return
    if args.family=='pilot':
        for family,targets in [('control',[191]),('self',[192]),('rare',[100]),('self',[188,184])]:
            options=vars(args).copy();options.update(family=family,targets=targets)
            main(argparse.Namespace(**options))
        return
    bank,pairs=banks()
    pairs=pairs[args.family]
    dimension=7 if args.family=='seven' else 8
    if args.family=='control':
        args.targets=[191]
    if args.family=='rare':
        args.targets=[100]
    exe,digest=compiler()
    selected=pairs[args.start:args.stop];cap=factorial(dimension)
    family_label=args.family
    if args.family=='rare' and (args.overlap_lo,args.overlap_hi)!=(1,8):
        family_label=f'rare-{args.overlap_lo}-{args.overlap_hi}'
    dest=HERE/f'{family_label}-results.json'
    inputs=('248-rooted-arm-capacity/parents.json','267-fixed-arm-extensions/donor-paths.json.gz',
            '270-optimal-seven-dimensional-arms/q8-primer-arms.json','270-optimal-seven-dimensional-arms/palani-q7.json',
            '276-partners-of-optimal-arms/input-arms.json','276-partners-of-optimal-arms/isometry-orbit.json',
            '246-eight-dimensional-parents/comparison.json')
    source_hashes={p:sha256((M/p).read_bytes()).hexdigest() for p in inputs}
    archive=read(dest) if dest.exists() else dict(native_sha256=digest,dimension=dimension,
        catalogue_pairs=len(pairs),inputs_sha256=source_hashes,labels={},cases={})
    assert archive['native_sha256']==digest and archive['inputs_sha256']==source_hashes
    for a,b in selected:
        archive['labels'][a]=bank[a];archive['labels'][b]=bank[b]
    for d in archive['labels'].values(): checked(d,dimension)
    with TemporaryDirectory() as raw:
        folder=Path(raw)
        for target in args.targets:
            for ai,bi in selected:
                p,q=bank[ai],bank[bi]
                key=f'{ai}|{bi}|{target}'
                record=archive['cases'].setdefault(key,dict(a=ai,b=bi,target=target,rank_end=0,
                              candidate_frames=0,successful_frames=0,states=0,histogram={}))
                audit = 'L' if args.family=='rare' else 'F' if args.family=='self' and target>=188 else 'P' if args.family in ('self','seven') else '-'
                if audit!='-':
                    suffix='_'+family_label if family_label.startswith('rare-') else ''
                    counts=HERE/'alignment-counts'/f'{ai}_{bi}_{target}{suffix}.txt.gz'
                    counts.parent.mkdir(exist_ok=True)
                    audit_lines=[]
                    if counts.exists():
                        audit_lines=[v for v in gzip.decompress(counts.read_bytes()).decode('ascii').splitlines()
                                     if int(v.split(' ',2)[1])<record['rank_end']]
                    record['alignment_counts']=counts.relative_to(HERE).as_posix()
                while record['rank_end']<cap:
                    remaining=None
                    if args.until:
                        now=datetime.now(timezone.utc)
                        finish=now.replace(**dict(zip(('hour','minute','second'),map(int,args.until.split(':')))),microsecond=0)
                        remaining=(finish-now).total_seconds()
                        if remaining<=0:
                            save(dest,archive);return
                    start=record['rank_end'];end=min(cap,start+args.stride)
                    output=folder/'result.txt'
                    data=f'{len(p)} {len(q)}\n'+ ' '.join(map(str,p))+'\n'+' '.join(map(str,q))+'\n'
                    try:
                        min_overlap=args.overlap_lo if args.family=='rare' else 1
                        max_overlap=args.overlap_hi if args.family=='rare' else 256
                        record['minimum_full_overlap']=min_overlap
                        record['maximum_full_overlap']=min(max_overlap,2*(len(p)+len(q)-1-target)+1)
                        subprocess.run([str(exe),str(target),str(min_overlap),str(max_overlap),str(start),str(end),str(output),str(dimension),audit,str(os.getpid())],
                                       input=data,text=True,check=True,timeout=remaining)
                    except subprocess.TimeoutExpired:
                        save(dest,archive);return
                    for line in output.read_text(encoding='ascii').splitlines():
                        tag,*values=line.split()
                        if tag=='W':
                            witness=decode_frame(values,p,q,dimension)
                            assert witness['edges']>=target
                            if 'witness' not in record or witness['edges']>record['witness']['edges']:
                                record['witness']=witness
                                print('path',key,witness['edges'],flush=True)
                                if witness['edges']>=192 and dimension==8:
                                    save(HERE/'longer-snake.json',dict(donors=[ai,bi],**witness))
                        elif tag=='S':
                            frames, successes, states=map(int,values)
                            record['candidate_frames']+=frames;record['successful_frames']+=successes;record['states']+=states
                        elif tag=='H':
                            hist={str(k):int(n) for k,n in enumerate(values) if int(n)}
                            assert sum(hist.values())==(end-start)*(1<<dimension)
                            record['histogram']=dict(Counter(record['histogram'])+Counter(hist))
                        elif tag in ('F','P','L'):
                            assert tag==audit
                            audit_lines.append(line)
                        else: raise ValueError(tag)
                    if audit!='-':
                        pending=counts.with_suffix('.part')
                        pending.write_bytes(gzip.compress(('\n'.join(audit_lines)+'\n' if audit_lines else '').encode('ascii'),mtime=0))
                        pending.replace(counts)
                    record['rank_end']=end
                    if end==cap:
                        print(key,record['candidate_frames'],record['successful_frames'],record['states'],flush=True)
                        record['overlap_moments']=audit_moments(record['histogram'],p,q,dimension)
                        if ai==bi=='donor-20':
                            old=read(M/'276-partners-of-optimal-arms/isometry-orbit.json')['histogram']
                            assert record['histogram']=={str(99-int(d)):v for d,v in old.items()}
                            record['matches_round276_histogram']=True
                    save(dest,archive)
                    if args.stop_at_witness and record.get('witness'):break
                if args.stop_at_witness and record.get('witness'):return


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('family',choices=['pilot','campaign','optimise','control','self','rare','seven','wide'])
    parser.add_argument('targets',type=int,nargs='*')
    parser.add_argument('--stride',type=int,default=5040)
    parser.add_argument('--start',type=int,default=0)
    parser.add_argument('--stop',type=int)
    parser.add_argument('--until')
    parser.add_argument('--overlap-lo',type=int,default=1)
    parser.add_argument('--overlap-hi',type=int,default=8)
    parser.add_argument('--stop-at-witness',action='store_true')
    main(parser.parse_args())
