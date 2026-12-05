"""Assemble the 92-edge nonterminal-return certificate coverage by labelled window."""
from windows import HERE,read,save
from return_census import geometries


def main():
    geometry=geometries()
    data=read(HERE/'return-census.json') if (HERE/'return-census.json').exists() else {}
    first=read(HERE/'genuine-return.json') if (HERE/'genuine-return.json').exists() else {}
    old=read(HERE.parent/'audit/native-return-families.json')['summary']['92']
    windows={k:[] for k in old['after_transfer']}
    total=0
    masks={}
    for key,r in geometry.items():
        verified=[]
        for q in (0,1):
            case=data.get(key,{}).get('cases',{}).get(str(q),{})
            if case.get('status')=='transfer':
                case=first['cases'][case['source']]
            if case.get('status')=='excluded':
                assert (HERE/'proofs'/case['proof']).is_file()
                verified.append(q)
                total+=1
        masks[key]=dict(verified=verified,complete=len(verified)==2)
        for w in r['representatives']:
            windows[w].append(key)
    covered={w:all(masks[k]['complete'] for k in subset) for w,subset in windows.items()}
    result=dict(solver_parity_cases_closed=total,solver_parity_cases_total=30,
                native_occupancies_closed=sum(r['complete'] for r in masks.values()),
                masks=masks,open_or_closed_by_window=covered,required_masks=windows,
                labelled_windows_covered_at_192=25-len(covered)+sum(covered.values()))
    save(HERE/'return-coverage.json',result)
    print('Closed',total,'of 30 parity cases and',result['labelled_windows_covered_at_192'],'of 25 labelled windows.')


if __name__=='__main__':
    main()
