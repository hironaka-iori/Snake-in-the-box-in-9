"""Place all twelve directed Palani optima on both exact Q7 native occupations."""
from itertools import groupby,permutations
from pathlib import Path
import json
from six import checked

HERE=Path(__file__).resolve().parent


def main(stem):
    d=json.loads((HERE/f'{stem}.json').read_bytes())
    bank=json.loads((HERE.parents[1]/'270-optimal-seven-dimensional-arms/palani-q7.json').read_bytes())['paths']
    axis=d['axis'];side=d['side'];out={}
    for case in ('before','after'):
        p=d[case]
        native=frozenset(v for v in p if v>>axis&1==side)
        changed=d['long' if case=='before' else 'short']
        groups=[list(q) for _,q in groupby(p,lambda v:v>>axis&1)]
        stable=next(q for q in groups if len(q)==13 and q[0]>>axis&1==side)
        required=[frozenset(q) for q in (changed,stable)]
        hits=[]
        for name,data in bank.items():
            path=data['q7_parent'];checked(path,7)
            for src_axis in range(7):
                for src_side in (0,1):
                    near=[v for v in path if v>>src_axis&1==src_side]
                    if len(near)!=len(native):continue
                    for perm in permutations(b for b in range(7) if b!=axis):
                        rule=dict(zip([b for b in range(7) if b!=src_axis],perm))|{src_axis:axis}
                        table=[0]
                        for i in range(7):table += [v^(1<<rule[i]) for v in table]
                        rel=[table[v]^table[near[0]] for v in near]
                        for anchor in native:
                            if not all((anchor^r) in native for r in rel):continue
                            shift=anchor^table[near[0]]
                            q=[table[v]^shift for v in path]
                            checked(q,7)
                            gs=[list(r) for _,r in groupby(q,lambda u:u>>axis&1)]
                            inside={frozenset(r) for r in gs[1:-1]}
                            hits.append(dict(table_row=name,axes=[rule[i] for i in range(7)],
                                translation=shift,both_nonterminal=all(r in inside for r in required),vertices=q))
        out[case]=dict(native=sorted(native),required_runs=[changed,stable],
                       appropriate_placements=sum(r['both_nonterminal'] for r in hits),
                       all_placements=hits,distinct_supports=len({frozenset(r['vertices']) for r in hits}))
        print(case,len(hits),out[case]['distinct_supports'],out[case]['appropriate_placements'])
    assert not out['before']['all_placements']
    assert any(frozenset(r['vertices'])==frozenset(d['after']) for r in out['after']['all_placements'])
    (HERE/f'{stem}-optimum-replay.json').write_text(json.dumps(out,separators=(',',':'))+'\n')


if __name__=='__main__':
    for stem in ('q7','q7-trim'):main(stem)
