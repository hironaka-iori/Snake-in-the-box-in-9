"""Complete the 188-edge independent decision after disjoint four-site certificates."""
import gzip
import json
from horizontal_deletions import HERE, evaluate, read, relative_permutation


def main():
    bank=read(HERE.parent/'self-results.json')
    a=bank['labels']['donor-20']
    cases=json.loads(gzip.decompress((HERE/'star-certificates.json.gz').read_bytes()))
    rows=[]
    for rank,t,overlap,stars in cases['188']:
        if stars:
            continue
        p=relative_permutation(rank,8)
        b=[t^sum(1<<p[k] for k in range(8) if v>>k&1) for v in a]
        assert len(set(a)&set(b))==overlap
        out=evaluate(a,b,188,overlap_omissions=True)
        out['surviving_subsets']=len(out.pop('surviving_port_sets'))
        out.update(rank=rank,translation=t,overlap=overlap)
        rows.append(out)
    (HERE/'threshold188-remainder.json').write_text(json.dumps(rows,indent=2)+'\n',encoding='utf8',newline='\n')
    print('residual placements',len(rows),'subsets',sum(r['crossing_subsets'] for r in rows),
          'after omissions',sum(r['surviving_subsets'] for r in rows),
          'degrees and size',sum(r.get('degree_feasible_pairs',0) for r in rows))


if __name__=='__main__':
    main()
