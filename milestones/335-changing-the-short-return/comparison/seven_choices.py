"""Compare all locally longest and one-shorter Q7 returns to known 48--50-edge paths."""
from collections import Counter
from itertools import groupby,permutations
from pathlib import Path
import sys
import json
from six import checked

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/'330-lengthening-two-returns/comparison'))
from alignment import inputs


def aligned(p,arm,normal,n=7):
    for axis in range(n):
        gs=[list(g) for _,g in groupby(p,lambda u:u>>axis&1)]
        for r in gs[1:-1]:
            if len(r)!=len(arm):continue
            for t in (arm,arm[::-1]):
                mapping={axis:normal}
                for v,u,w,x in zip(r,r[1:],t,t[1:]):
                    i=(v^u).bit_length()-1;j=(w^x).bit_length()-1
                    if (i in mapping and mapping[i]!=j) or (j in mapping.values() and mapping.get(i)!=j):break
                    mapping[i]=j
                else:
                    left=sorted(set(range(n))-mapping.keys())
                    for seq in permutations(sorted(set(range(n))-set(mapping.values()))):
                        perm=mapping|dict(zip(left,seq))
                        table=[0]
                        for a in range(n):table += [v^(1<<perm[a]) for v in table]
                        shift=table[r[0]]^t[0]
                        yield [table[u]^shift for u in p]


def main():
    sub=json.loads((HERE/'native-options.json').read_bytes())
    bank,opt=inputs(7);all_paths=list(opt.values())+list(bank.values())
    out={}
    for name in ('q7','q7-trim'):
        row=json.loads((HERE/f'{name}.json').read_bytes())
        fixed={frozenset(r) for r in row['other_native']};a=row['axis'];side=row['side']
        gs=[list(g) for _,g in groupby(row['before'],lambda u:u>>a&1)]
        arm=next(g for g in gs if frozenset(g) in fixed and len(g)==13)
        options={frozenset(r):dict(return_path=r,maximum_fifty_excluded=True,best_observed=-1)
                 for r in sub[name]['longest']+sub[name]['one_shorter']}
        for donor,p in all_paths:
            for q in aligned(p,arm,a):
                groups=[list(g) for _,g in groupby(q,lambda u:u>>a&1)]
                near={frozenset(g) for g in groups if g[0]>>a&1==side}
                change=near-fixed
                if not fixed<=near or len(change)!=1:continue
                c=change.pop()
                if c not in options or c not in {frozenset(g) for g in groups[1:-1]}:continue
                record=options[c]
                if len(q)==51:record['maximum_fifty_excluded']=False
                if len(q)-1>record['best_observed']:
                    checked(q,7)
                    record.update(best_observed=len(q)-1,donor=donor,witness=q)
        out[name]=list(options.values())
        print(name,[(len(k)-1,r['best_observed'],r['maximum_fifty_excluded']) for k,r in options.items()])
    (HERE/'q7-options.json').write_text(json.dumps(out,indent=1)+'\n')


if __name__=='__main__':main()
