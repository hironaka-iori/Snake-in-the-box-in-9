"""Scan every facet and choice of marked arm and two nonterminal returned runs."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, groupby
import gzip
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]


def check(p,n):
    assert len(set(p))==len(p) and all(0<=v<1<<n for v in p)
    assert all(((p[i]^p[j]).bit_count()==1)==(j==i+1)
               for j in range(len(p)) for i in range(j))


def canonical(p):
    def word(q):
        renaming={}
        return bytes(renaming.setdefault(a^b,len(renaming)) for a,b in zip(q,q[1:]))
    return min(word(p),word(p[::-1]))


def banks():
    src=M/'272-forty-nine-edge-parents'
    data=gzip.decompress((src/'q6-parents.hex.gz').read_bytes())
    r=json.loads((src/'q7-single-crossings-replay.json').read_bytes())
    assert sha256(data).hexdigest()==r['q6_data_sha256']
    six=[bytes.fromhex(line.decode()) for line in data.splitlines() if len(line)==54]
    assert len(six)==r['larger_q6_rooted_parents']['26']==1 and r['maximum_q6']==26
    seven=json.loads((M/'270-optimal-seven-dimensional-arms/palani-q7.json').read_bytes())['paths']
    eight=json.loads((M/'248-rooted-arm-capacity/parents.json').read_bytes())['rows']
    return {6:{'Round 272':list(six[0])},
            7:{k:v['q7_parent'] for k,v in seven.items()},
            8:{'Carlson':next(r['path'] for r in eight if r['donor_index']==20)}}


def inspect(n,bank):
    unique={}
    for name,p in bank.items():
        check(p,n)
        unique.setdefault(canonical(p),(name,p))
    selected={}
    special={}
    counts=Counter()
    by_pair={}
    rows=[]
    for name,p in unique.values():
        for axis in range(n):
            groups=[list(g) for _,g in groupby(range(len(p)),lambda i:p[i]>>axis&1)]
            for i,run in enumerate(groups):
                length=len(run)-1
                side=p[run[0]]>>axis&1
                others=[j for j,s in enumerate(groups) if j!=i and p[s[0]]>>axis&1==side]
                eligible=[j for j in others if 0<j<len(groups)-1]
                for j,k in combinations(eligible,2):
                    pair=tuple(sorted((len(groups[j])-1,len(groups[k])-1)))
                    assert min(pair)>=2
                    r=dict(path=name,axis=axis,side=side,marked=i,returned=[j,k],
                           interval=[run[0],run[-1]],arm=length,return_lengths=pair,
                           horizontal_runs=[len(g)-1 for g in groups])
                    rows.append(r)
                    if length>by_pair.get(pair,-1):
                        by_pair[pair]=length
                        selected[pair]=r
                    for label,allow in [('any extra runs',True),
                                        ('exactly two other nonterminal native runs',len(eligible)==2),
                                        ('exactly two other native runs of any kind',len(others)==2)]:
                        if not allow:
                            continue
                        for s in range(pair.count(2)+1):
                            key=(label,s)
                            counts[key]+=1
                            if length>special.get(key,{}).get('arm',-1):
                                special[key]=r
    front=[pair for pair,h in sorted(by_pair.items()) if not any(
        other!=pair and other[0]<=pair[0] and other[1]<=pair[1] and m>=h for other,m in by_pair.items())]
    return dict(input_paths=len(bank),shapes=len(unique),coordinate_facets=2*n*len(unique),
                marked_triples=len(rows),length_pairs=[selected[k] for k in sorted(by_pair)],
                undominated=[selected[k] for k in front],records=[dict(restriction=k[0],
                minimum_two_edge_returns=k[1],marked_triples=counts[k],attainer=v) for k,v in special.items()]),rows


def main():
    out={}
    for n,bank in banks().items():
        r,rows=inspect(n,bank)
        out[n]=r
        print(n,'frontier',[(x['return_lengths'],x['arm']) for x in r['undominated']])
        if n==8:
            best=max(x['arm'] for x in rows)
            p=bank['Carlson']
            marks=[x for x in rows if x['arm']==best]
            evidence=dict(dimension=8,edges=len(p)-1,vertices=p,distinct=len(set(p)),
                          checked_pairs=len(p)*(len(p)-1)//2,markings=marks)
            (HERE/'carlson.json').write_text(json.dumps(evidence,indent=2)+'\n',encoding='utf8',newline='\n')
    (HERE/'optima.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8',newline='\n')


if __name__=='__main__':
    main()
