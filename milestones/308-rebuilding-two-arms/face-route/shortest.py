"""Construct a shortest snake through all four components of the 960-mask type."""
from collections import Counter, deque
from itertools import permutations, product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
DIM = 5
mask = 434365980
selected = {i for i in range(1 << DIM) if mask >> i & 1}


def shortest(u, v, blocked):
    queue, parent = deque([u]), {u: None}
    while queue:
        x = queue.popleft()
        if x == v:
            path = []
            while x is not None:
                path.append(x)
                x = parent[x]
            return path[::-1]
        for j in range(DIM):
            y = x ^ (1 << j)
            if y not in blocked and y not in parent:
                queue.append(y)
                parent[y] = x
    return None


def connector(u, v, lane):
    private = 1 << (DIM+lane)
    one = shortest(u, v, selected-{u,v})
    high = shortest(u, v, set())
    if one is not None and len(one)+2 <= len(high)+4:
        return [u] + [x^private for x in one] + [v]
    spare = 1 << 8
    return [u,u^private] + [x^private^spare for x in high] + [v^private,v]


def main():
    pieces = [[3,2,10,14,15,13,9], [27], [22,23,21,17,16,24,28], [4]]
    assert {v for path in pieces for v in path} == selected
    hist, best = Counter(), None
    for arrangement in permutations(pieces):
        for order in product(*[(p, p[::-1]) if len(p)>1 else (p,) for p in arrangement]):
            path=list(order[0])
            for j, piece in enumerate(order[1:]):
                path.extend(connector(path[-1],piece[0],j)[1:])
                path.extend(piece[1:])
            assert len(set(path))==len(path)
            assert all((u^v).bit_count()==1 for u,v in zip(path,path[1:]))
            assert sum((u^v).bit_count()==1 for i,u in enumerate(path) for v in path[i+1:])==len(path)-1
            assert {x for x in path if x<32} == selected
            hist[len(path)-1]+=1
            if best is None or len(path)<len(best):
                best=path
    assert sum(hist.values())==96 and len(best)==26 and max(best)<256
    result=dict(five_face_mask=mask,orientations=sum(hist.values()),minimum_by_length=dict(sorted(hist.items())),
                minimum_edges=len(best)-1,attained_in_dimension=8,vertices=best)
    (HERE/"shortest.json").write_text(json.dumps(result,indent=2)+"\n",encoding="ascii")
    print(sorted(hist.items()),best)


if __name__=="__main__":
    main()
