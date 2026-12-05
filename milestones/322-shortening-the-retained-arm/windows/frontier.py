"""Rank the shorter retained windows by possible returns to their original facet."""
from argparse import ArgumentParser
from facets import chambers,classification
from windows import HERE,DONORS,match,patterns,read,save


def main():
    parser=ArgumentParser()
    parser.add_argument('lengths',nargs='*',type=int,default=[93,92])
    args=parser.parse_args()
    direct=read(HERE/'decisions.json')
    old=read(HERE/'facet-windows.json')
    states=read(HERE/'facet-cases.json')
    catalogue=patterns(classification(old,states,direct))
    missing={}
    full={}
    for n in args.lengths:
        for d,p in DONORS.items():
            for j in range(len(p)-n):
                core=p[j:j+n+1]
                key=f'{d}-{j}-{n}'
                transfer=match(core,catalogue)
                if transfer:
                    continue
                masks,inherited,invalid=chambers(core,catalogue)
                live=[]
                for k,r in masks.items():
                    available=[q for q in (0,1)
                               if states.get(k,{}).get('cases',{}).get(str(q),{}).get('status')
                               not in ('excluded','parity')]
                    if not available:
                        continue
                    neighbours={v:sum((v^w).bit_count()==1 for w in r['other']) for v in r['other']}
                    singletons=[v for v,dg in neighbours.items() if dg==0]
                    available=[q for q in available if all(v.bit_count()%2==q for v in singletons)]
                    if not available:
                        continue
                    return_edges=sum(neighbours.values())//2
                    live.append(dict(mask=k,unknown_parities=available,native_sites=len(r['occupied']),
                                     off_core_sites=len(r['other']),off_core_edges=return_edges))
                missing[key]=dict(undecided_cases=sum(len(r['unknown_parities']) for r in live),
                                  possible_native_sets=len(masks),masks=live)
        data=[(k,v) for k,v in missing.items() if k.endswith('-'+str(n))]
        full[n]=dict(unsettled=len(data),with_edge_in_off_core_native_set=sum(
            any(d['off_core_edges']>0 for d in r['masks']) for _,r in data))
        if n==93:
            print('93-edge windows and unresolved native cases:',[(k,r['undecided_cases']) for k,r in data])
    save(HERE/'frontier.json',dict(lengths=full,windows=missing))
    print(full)


if __name__=='__main__':
    main()
