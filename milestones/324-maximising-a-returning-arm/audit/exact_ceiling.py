"""Combine covered exact lengths with the all-length ceiling from Round 323."""
from collections import Counter
from hashlib import sha256
import gzip
import json
from replay import HERE, read


def invalid(r):
    return r.get('status')!='excluded'


def main():
    sets=read(HERE.parent/'native-59-5-91.json')
    geometry=read(HERE/'threshold-evidence.json')
    outcomes=read(HERE.parent/'exact-lengths.json')
    cumulative=read(HERE.parents[1]/'323-return-at-91/audit/coverage.json')
    assert '59-5-91' in cumulative['closed_windows']
    reports={}
    derivations={}
    for h,mask in sets.items():
        run=mask['run']
        possible_ports={int(run[0] in p)+2*int(run[-1] in p) for p in geometry['masks'][h]['ports']}
        assert possible_ports=={1,2,3}
        rows=outcomes[h]
        covered={}
        for key,row in rows.items():
            t,colour,*ports=key.split('-')
            assert row['target']==int(t) and row['majority']==int(colour)
            assert row.get('main_crossing_bits')==(int(ports[0][-1]) if ports else None)
            if invalid(row):
                continue
            hsh=sha256()
            with gzip.open(HERE.parent/'proofs'/row['proof'],'rb') as f:
                for blk in iter(lambda:f.read(262144),b''):
                    hsh.update(blk)
            assert row['proof']==row['cnf_sha256']+'.lrat.gz' and hsh.hexdigest()==row['raw_sha256']
            assert row['replay'].startswith('VERIFIED UNSAT ')
            covered[key]=row['cnf_sha256']
        upper=191
        while True:
            good=all(f'{upper}-{c}' in covered or all(f'{upper}-{c}-port{p}' in covered for p in possible_ports)
                     for c in ([0] if upper%2 else [0,1]))
            if not good:
                break
            upper-=1
        derivations[h]=dict(inherited_upper=191,combined_upper=upper,covered=covered,
                            status_counts=dict(Counter(r['status'] for r in rows.values())))
    result=dict(window='59-5-91',combined_upper=max(row['combined_upper'] for row in derivations.values()),masks=derivations)
    (HERE/'exact-coverage.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8',newline='\n')
    print('combined ceiling',result['combined_upper'],'per mask',{h:r['combined_upper'] for h,r in derivations.items()})


if __name__=='__main__':
    main()
