"""Choose every opposite-facet site after a native return port has moved."""
from argparse import ArgumentParser
from itertools import groupby
from pathlib import Path
import random
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'328-rebuilding-a-near-record-double-return'))
import reconnect
from reconnect import decision, interval, read, rebuild, save

def main():
    ap=ArgumentParser()
    ap.add_argument('minimum',type=int)
    ap.add_argument('--parents',nargs='+',default=['near190-any','records-any'])
    ap.add_argument('--indices',type=int,nargs='+')
    ap.add_argument('--seconds',type=float,default=6)
    ap.add_argument('--seed',type=int,default=329)
    ap.add_argument('--pin',type=int,default=0)
    ap.add_argument('--certify',action='store_true')
    ap.add_argument('--two-returns',action='store_true')
    args=ap.parse_args()
    bank=read(HERE/'geometry/catalogue.json')
    reconnect.HERE=HERE
    rng=random.Random(args.seed)
    ledger=[]
    with TemporaryDirectory() as temp:
        scratch=Path(temp)
        binaries=rebuild.masks.compilers(scratch) if args.certify else None
        for label in args.parents:
            row=bank[label]
            source=row['ordered_vertices']
            runs=[list(g) for _,g in groupby(source,lambda v:v>>8)]
            for i in (args.indices if args.indices is not None else range(len(row['moves']))):
                move=row['moves'][i]
                native={v for v in source if v<256}-{move['removed']}|{move['added']}
                required=native|set(move['far_ports'])
                if args.two_returns:
                    # Choose a second previously nonterminal native component.
                    old=[j for j in row['native_run_indices'] if j not in (row['marked_run'],move['run_index'])
                         and 0<j<len(runs)-1]
                    s=max((runs[j] for j in old),key=len)
                    required|={s[0]+256,s[-1]+256}
                banned=set(range(256))-native
                eligible=sorted(v for v in source if v>=256 and v not in required and
                                all(len(set(interval.N[w])&required)<2 for w in set(interval.N[v])&required)
                                and len(set(interval.N[v])&required)<=2)
                pins=rng.sample(eligible,min(args.pin,len(eligible)))
                for q in ([0,1] if args.minimum%2==0 else [0]):
                    result=decision(required,args.minimum,q,pins,banned,args.seconds,rng.randrange(2**30),scratch,binaries)
                    result.update(parent=label,move=i,old_native=move['removed'],new_native=move['added'],
                                  required_second_return=args.two_returns)
                    ledger.append(result)
                    save(HERE/f'decisions-{args.seed}.json',ledger)
                    print(label,i,args.minimum,q,result['status'],result.get('edges'),flush=True)
                    if result.get('edges',0)>=192:
                        return

if __name__=='__main__':
    main()
