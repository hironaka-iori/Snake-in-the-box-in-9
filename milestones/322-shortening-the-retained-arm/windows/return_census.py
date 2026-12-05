"""Decide target 192 for the 15 native occupancies permitting a nonterminal return."""
from argparse import ArgumentParser
from datetime import datetime,timezone
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from facets import canonical
from return_search import decide,short_cycles
from windows import HERE,read,rebuild,save


def other_path(extra):
    s=set(extra)
    edges={v:{w for w in s if (v^w).bit_count()==1} for v in s}
    ends=sorted(v for v in s if len(edges[v])==1)
    assert len(ends)==2 and all(len(ns) in (1,2) for ns in edges.values())
    p=[ends[0]]
    for v in p:
        left=edges[v]-set(p)
        if left:
            w,=left
            p.append(w)
    assert set(p)==s and len(p) in (3,4)
    return p


def geometries():
    prior=read(HERE.parent/'audit/native-return-families.json')
    masks={}
    for key in prior['summary']['92']['after_transfer']:
        r=prior['rows'][key]
        for group in r['groups']:
            if group['inherited'] is not None:
                continue
            for chart in group['charts']:
                run=chart['run']
                other=other_path(chart['other'])
                R,X=canonical(run,other)
                ident=sha256(bytes(sorted(R+X))).hexdigest()[:24]
                extra_ports={other[0],other[-1]}
                contacts=set(chart['ports'])
                assert extra_ports<=contacts and contacts-extra_ports in (
                    {run[0]},{run[-1]},{run[0],run[-1]})
                row=masks.setdefault(ident,dict(run=run,returned=other,canonical=sorted(R+X),
                                                representatives=[],ports_by_window={}))
                assert row['canonical']==sorted(R+X)
                if key not in row['representatives']:
                    row['representatives'].append(key)
                row['ports_by_window'].setdefault(key,[]).append(chart['ports'])
    assert len(masks)==15
    return masks


def main():
    ap=ArgumentParser()
    ap.add_argument('--seconds',type=int,default=6)
    ap.add_argument('--target',type=int,default=192)
    ap.add_argument('--bridges',action='store_true')
    ap.add_argument('--seed',type=int,default=1)
    ap.add_argument('--limit',type=int,default=100)
    ap.add_argument('--until')
    args=ap.parse_args()
    dest=HERE/('return-census.json' if args.target==192 else f'return-census-{args.target}.json')
    report=read(dest) if dest.exists() else {}
    masks=geometries()
    donor30=read(HERE/'genuine-return.json') if (HERE/'genuine-return.json').exists() else {}
    n=0
    with TemporaryDirectory() as tmp:
        folder=Path(tmp)
        tools=rebuild.masks.compilers(folder)
        for k,mask in masks.items():
            row=report.setdefault(k,dict(**mask,cases={}))
            assert row['canonical']==mask['canonical']
            run,other=mask['run'],mask['returned']
            bridges=short_cycles(run,other) if args.bridges else []
            if bridges:
                row['initial_bridge_cycles']=bridges
            for q in ([0] if args.target%2 else [0,1]):
                if ('30-0-92' in mask['representatives'] and donor30.get('runs')==[run] and
                    donor30['returned_run'] in (other,other[::-1])):
                    source=f'{args.target}-0-{q}'
                    old=donor30['cases'].get(source,{})
                    if old.get('status') in ('excluded','witness'):
                        row['cases'][str(q)]=dict(status='transfer',source=source)
                prior=row['cases'].get(str(q),{})
                if prior.get('status') in ('excluded','transfer','witness'):
                    continue
                if prior.get('status')=='open' and prior['seconds']>=args.seconds and (
                    prior['seed']==args.seed and bool(prior['initial_cycles'])==bool(bridges)):
                    continue
                if n>=args.limit:
                    save(dest,report)
                    return
                if args.until and (datetime.fromisoformat(args.until)-datetime.now(timezone.utc)).total_seconds()<args.seconds+7:
                    save(dest,report)
                    return
                n+=1
                decision=decide(run,other,args.target,q,folder,tools,args.seconds,args.seed,bridges)
                row['cases'][str(q)]=decision
                save(dest,report)
                print(mask['representatives'],k,q,decision['status'],flush=True)
                if decision['status']=='witness':
                    return
            save(dest,report)
    colours=[0] if args.target%2 else [0,1]
    print('Closed native occupancies:',sum(all(r['cases'].get(str(q),{}).get('status')
          in ('excluded','transfer') for q in colours) for r in report.values()),'of 15',flush=True)


if __name__=='__main__':
    main()
