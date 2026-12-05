"""Check which labelled 93-edge windows can have a nonterminal return at length 192."""
from itertools import combinations
from windows import DONORS,HERE,OLD,match,patterns,save


def main():
    rows={}
    for d,p in DONORS.items():
        for j in range(4):
            q=p[j:j+94]
            holes=[v for v in range(256) if all((v^w).bit_count()>1 for w in q)]
            edges=[(a,b) for a,b in combinations(holes,2) if (a^b).bit_count()==1]
            centres=[a for a in holes if sum(a in e for e in edges)>=2]
            case=dict(holes=holes,edges=edges)
            if centres:
                hit=match(q,patterns({'central91':OLD['central91']}))
                assert hit and (d,j) in ((69,3),(73,3))
                case['excluded_by']=hit
            rows[f'{d}-{j}']=case
    assert len(rows)==20
    save(HERE/'return-threshold.json',rows)
    print('All 20 checked; only two hole graphs contain a three-vertex path; both intervals contain central91.')


if __name__=='__main__':
    main()
