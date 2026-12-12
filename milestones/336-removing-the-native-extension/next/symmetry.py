"""Record the conditional transfer between the two reflected sets of native return tips."""
from placements import HERE,PRIOR,read,save,checked,path


def reflect(v):
    return v&~96|(1-(v>>5&1))<<6|(1-(v>>6&1))<<5


def main():
    q=read(HERE/'paths-34.json.gz')
    lookup={frozenset(p):i for i,p in enumerate(q)}
    mate=[lookup[frozenset(map(reflect,p))] for p in q]
    assert all(i!=j and mate[j]==i for i,j in enumerate(mate))
    arms=read(PRIOR/'census.json')['fixed']
    short,=read(PRIOR/'maximum-18.json.gz')
    for arm in ([42]+arms[0],short):assert list(map(reflect,arm))==arm
    B=arms[1];Bs=list(map(reflect,B))
    assert set(B)-set(Bs)=={228} and set(Bs)-set(B)=={132}
    assert (B[0],B[-1],Bs[0],Bs[-1])==(201,133,201,229)
    rows=read(HERE/'eight-seeds.json')
    sources=PRIOR.parent/'334-rebuilding-all-long-returns/near'
    sources_by_set={frozenset(read(sources/r['source_file'])['vertices']):r['archive'] for r in rows}
    matches=[]
    for r in rows:
        p=read(sources/r['source_file'])['vertices'];checked(p)
        if {388,389}&set(p):continue
        mapped=set(map(reflect,p))^{132,228};order=path(mapped)
        assert order is not None
        checked(order)
        receiver=sources_by_set[frozenset(order)]
        matches.append(dict(source=r['archive'],receiver=receiver))
    save(HERE/'reflected-34.json.gz',dict(mates=mate,orbits=len(mate)//2,examples=matches))
    print(len(mate)//2,matches)


if __name__=='__main__':main()
