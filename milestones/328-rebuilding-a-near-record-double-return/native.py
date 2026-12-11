"""Optimise the ten possible native occupations for the intact and one-tip families."""
from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory
from reconnect import HERE, M, read, save, rebuild, source
from threshold import pieces

def cases():
    p,main,ret=source('near190','any')
    native={v for v in p if v<256}
    masks=read(HERE/'audit/masks.json')
    rows={}
    for name,group in masks.items():
        for d in group['geometries']:
            remove=set() if name=='intact' else {int(name)}
            selected=(native-remove)|set(d['add'])
            key=','.join(map(str,sorted(selected^native))) or 'intact'
            if key not in rows:
                parts=pieces(selected-set(main))
                parts.sort(key=lambda s:(-len(s),s))
                assert len(parts)>=2 and len(parts[1])>=3 and all(len(r)==1 for r in parts[2:])
                rows[key]=dict(runs=[main,*parts],within=[])
            rows[key]['within'].append(name)
    return rows

def decide_case(group,minimum,colour,seconds,seed,work,checkers):
    from reconnect import decision
    main,*ret=group['runs']
    # For the two compulsory returned runs, both endpoint mirrors are required.
    native=set().union(main,*ret)
    fixed=native|{x+256 for r in ret for x in (r[0],r[-1])}
    return decision(fixed,minimum,colour,[],set(range(256))-native,seconds,seed,work,checkers)

if __name__=='__main__':
    ap=ArgumentParser()
    ap.add_argument('minimum',type=int)
    ap.add_argument('--seconds',type=float,default=5)
    ap.add_argument('--seed',type=int,default=3281)
    ap.add_argument('--keys',nargs='+')
    ap.add_argument('--certify',action='store_true')
    args=ap.parse_args()
    groups=cases()
    save(HERE/'native-cases.json',groups)
    rows=[]
    with TemporaryDirectory() as folder:
        work=Path(folder)
        checkers=rebuild.masks.compilers(work) if args.certify else None
        for k in (args.keys or groups):
            for q in ([0,1] if args.minimum%2==0 else [0]):
                result=decide_case(groups[k],args.minimum,q,args.seconds,args.seed,work,checkers)
                result.update(native_key=k,bank='near190',kind='any')
                rows.append(result)
                save(HERE/f'decisions-{args.seed}.json',rows)
                print(k,q,result['status'],result.get('edges'),flush=True)
                if result.get('edges',0)>=192:
                    raise SystemExit
