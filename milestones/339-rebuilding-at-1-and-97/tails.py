"""Complete both ends of the new core using only opposite sites."""
from pathlib import Path
import json,gzip
from collections import Counter

HERE=Path(__file__).resolve().parent
P=json.loads((HERE/'witness-184-eee006d33ba7.json').read_bytes())['vertices']
L=json.loads(gzip.open(HERE.parent/'336-removing-the-native-extension/next/paths-34.json.gz').read())
N=[{v^(1<<j) for j in range(9)} for v in range(512)]


def save(q,i,role):
    assert len(q)==len(set(q)) and all(0<=u<512 for u in q)
    for j,u in enumerate(q):
        assert all(((u^v).bit_count()==1)==(k+1==j) for k,v in enumerate(q[:j]))
    assert {257,353,417,434}<=set(q)
    name=f'{role}-{len(q)-1}-{i}.json'
    (HERE/name).write_bytes((json.dumps(dict(vertices=q,index34=i,edges=len(q)-1,
         extra_193=193 in q,checked_pairs=len(q)*(len(q)-1)//2),separators=(',',':'))+'\n').encode())
    return name


def options(p):
    rest=set(range(256,512))-set(p)
    for v in p[1:]:
        rest-=N[v]
    def grow(t,free):
        yield []
        for u in sorted(N[t]&free):
            for further in grow(u,free-N[t]):
                yield [u]+further
    return list(grow(p[0],rest))


def main():
    out=[]
    for i in [192,212]:
        middle=P[:P.index(457)][::-1]+[389,261,257]+L[i]+P[P.index(353):P.index(421)]
        for left in ([457],[449,193]):
            p=left+middle
            base=save(p,i,'core')
            A=options(p)
            B=options(p[::-1])
            best=max((a[::-1]+p+b for a in A for b in B if all(x!=y and y not in N[x]
                       for x in a for y in b)),key=len)
            assert len(best)==len(p)+max(map(len,A))+max(map(len,B))
            final=save(best,i,'ends')
            out.append(dict(index=i,extension=193 in p,core=base,first=Counter(map(len,A)),
                            second=Counter(map(len,B)),maximum=len(best)-1,witness=final))
            if 193 in p:
                save([461,463,455,487,486,494,492,488,480,448]+p,i,'partial')
    (HERE/'tails.json').write_bytes((json.dumps(out,indent=1)+'\n').encode())
    print(out)


if __name__=='__main__':
    main()
