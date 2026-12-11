"""Audit ordered whole-cube paths and locate their runs within the native graph."""
from itertools import groupby
from pathlib import Path
import gzip
import json
from compartments import HERE,SOURCE,component


def shape(p):
    def word(q):
        letters={}
        return tuple(letters.setdefault(a^b,len(letters)) for a,b in zip(q,q[1:]))
    return min(word(p),word(p[::-1]))


def inspect(p,fixed,bank,regions,max_support):
    assert len(p)==len(set(p)) and all(type(v)==int and 0<=v<512 for v in p)
    assert all(((w^v).bit_count()==1)==(j-i==1)
               for j,w in enumerate(p) for i,v in enumerate(p[:j]))
    facet=[list(g) for _,g in groupby(p,lambda v:v//256)]
    native=[(i,r,set(r)) for i,r in enumerate(facet) if r[0]<256]
    selected=set().union(*(s for _,_,s in native))
    assert set().union(*fixed)<=selected
    a=[]
    for i,r,s in native:
        found=[k for k,f in enumerate(fixed) if f<=s]
        if found:
            assert len(found)==1
            fixed_set=fixed[found[0]]
            info=dict(fixed_edges=len(fixed_set)-1,additional_native=sorted(s-fixed_set))
        else:
            found=[k for k,v in regions.items() if s<=v]
            assert len(found)==1
            k=found[0]
            info=dict(compartment=k,longest_index=max_support[k].get(frozenset(s)))
        a.append(dict(horizontal_index=i,native_edges=len(s)-1,nonterminal=0<i<len(facet)-1,
                      first=r[0],last=r[-1],**info))
    return dict(edges=len(p)-1,pairs=len(p)*(len(p)-1)//2,native=a,
                all_horizontal_lengths=[len(r)-1 for r in facet],
                equal_record_archive_indices=bank.get(shape(p),[]))


def main():
    d=json.loads(SOURCE.read_bytes())
    fixed=[set(d['fixed_runs'][k]) for k in ['0','6']]
    bank={}
    for i,row in enumerate(json.loads((HERE.parents[2]/'work/bank9.json').read_bytes())):
        bank.setdefault(shape(row['vertex_sequence']),[]).append(i)
    regions={k:set(component(k)) for k in (18,59)}
    max_support={k:{frozenset(p):i for i,p in enumerate(json.loads(gzip.decompress(
                (HERE.parent/f'maximum-{k}.json.gz').read_bytes())))} for k in regions}
    rows={}
    for path in sorted(HERE.parent.glob('witness-*.json')):
        w=json.loads(path.read_bytes())
        row=inspect(w['vertices'],fixed,bank,regions,max_support)
        assert row['edges']==w['edges']
        rows[path.name]=row
    (HERE/'witness-replay.json').write_text(json.dumps(rows,indent=1)+'\n')
    for k,r in rows.items():
        print(k,[(n['native_edges'],n['nonterminal']) for n in r['native']],r['equal_record_archive_indices'])


if __name__=='__main__':
    main()
