"""Certificates for the longest retained Q8 intervals at a prescribed number of crossings."""
from collections import deque
from itertools import combinations, permutations, product
from pathlib import Path
import argparse
import json

HERE = Path(__file__).resolve().parent
MILESTONES = HERE.parents[1]
NEIGHBOURS = [tuple(v ^ (1 << j) for j in range(8)) for v in range(256)]


def closed(sites):
    result = set(sites)
    for v in sites:
        result.update(NEIGHBOURS[v])
    return result


def patterns(holes, internal, terminal):
    """Induced disjoint two-edge paths and isolated vertices inside the holes."""
    triples = []
    for centre in sorted(holes):
        for a, b in combinations(sorted(set(NEIGHBOURS[centre]) & holes), 2):
            triples.append((a, centre, b))
    def combine(start, available, selected):
        if len(selected) == internal:
            for tips in combinations(sorted(available), terminal):
                if all((a ^ b).bit_count() > 1 for a, b in combinations(tips, 2)):
                    yield tuple(selected), tips
            return
        for j in range(start, len(triples)):
            piece = triples[j]
            if all(v in available for v in piece):
                yield from combine(j+1, available-closed(piece), selected+[piece])
    return combine(0, holes, [])


def fits(holes, k):
    # Two departures always give the most generous packing bound.
    for r in range((k-1)//2+1):
        for s in range(3):
            if 2+2*r+s >= k and 3*r+s <= len(holes):
                yield r, s


def connectors(u, v, allowed):
    queue=deque([u])
    parent={u:None}
    while queue:
        here=queue.popleft()
        if here==v:
            path=[]
            while here is not None:
                path.append(here)
                here=parent[here]
            yield path[::-1]
            return
        for nbr in NEIGHBOURS[here]:
            if nbr in allowed and nbr not in parent:
                parent[nbr]=here
                queue.append(nbr)


def end_colour(path, colour):
    if colour is None:
        return path
    def extend(p):
        if p[-1].bit_count()%2==colour:
            yield p
        elif p[-1]>=256:
            for x in NEIGHBOURS[p[-1]-256]:
                v=x+256
                if all((v^w).bit_count()>1 for w in p[:-1]):
                    yield p+[v]
    for right in extend(path):
        for left in extend(right[::-1]):
            return left[::-1]


def assemble(core, tails, colour=None):
    near = set(core)
    ports = {core[0],core[-1]}
    joins = []
    for arm, root in zip(tails,(core[0],core[-1])):
        previous = root
        for piece in arm:
            near.update(piece)
            ports.add(piece[0])
            joins.append((previous,piece[0]))
            if len(piece)==3:
                ports.add(piece[-1])
                previous=piece[-1]
    if any((u^v).bit_count() <= 1 for u,v in combinations(ports,2)):
        return
    empty = set(range(256))-near
    # A shortest path per joining pair gives an induced opposite-facet segment.
    # Reserve the closed neighbourhoods of unused ports and of earlier segments.
    for schedule in permutations(joins):
        segments={}
        occupied=set()
        for pair in schedule:
            start,end=pair
            available=(empty|{start,end})-closed(ports-{start,end})-closed(occupied)
            if start not in available or end not in available:
                break
            path=next(connectors(start,end,available),None)
            if path is None:
                break
            segments[pair]=path
            occupied.update(path)
        else:
            def lift(root, arm):
                tail=[root+256]
                previous=root
                for piece in arm:
                    tail.extend(v+256 for v in segments[previous,piece[0]][1:])
                    tail.extend(piece)
                    if len(piece)==3:
                        previous=piece[-1]
                        tail.append(previous+256)
                return tail
            left=lift(core[0],tails[0])
            right=lift(core[-1],tails[1])
            p=left[::-1]+core+right
            assert len(set(p))==len(p)
            assert all(((x^y).bit_count()==1)==(j==i+1)
                       for j,y in enumerate(p) for i,x in enumerate(p[:j]))
            coloured=end_colour(p,colour)
            if coloured:
                return coloured


def realise(core, pieces, tips, colour=None):
    # Order pieces outwards on each arm. A singleton can only be terminal.
    for order in permutations(pieces):
        for sides in product((False,True),repeat=len(order)):
            oriented=[a[::-1] if rev else a for a,rev in zip(order,sides)]
            for cut in range(len(oriented)+1):
                base=(oriented[:cut],oriented[cut:])
                arrangements=permutations([*( (v,) for v in tips),*([None]*(2-len(tips)))])
                for ends in set(arrangements):
                    tails=tuple(arm+[tip] if tip else arm for arm,tip in zip(base,ends))
                    p=assemble(core,tails,colour)
                    if p:
                        return p


def record(donor, k, bottom, through=False, colour=None):
    path=donor['path']
    tried=[]
    unresolved=[]
    for length in range(len(path)-1,bottom-1,-1):
        for start in range(len(path)-length):
            core=path[start:start+length+1]
            holes=set(range(256))-closed(core)
            admissible=0
            requested = [(k,0)] if through else fits(holes,k)
            for r,s in requested:
                for pieces,tips in patterns(holes,r,s):
                    if colour is not None and any(v.bit_count()%2!=colour for v in tips):
                        continue
                    admissible+=1
                    p=realise(core,pieces,tips,colour)
                    if p:
                        crossings=sum((u^v)==256 for u,v in zip(p,p[1:]))
                        assert crossings>=2*k+2 if through else crossings>=k
                        return dict(length=length, offset=start, upper=unresolved[0][0] if unresolved else length,
                                    source_length=len(path)-1, holes=sorted(holes), pieces=pieces, tips=tips,
                                    witness=p, crossings=crossings, earlier_unresolved=unresolved,
                                    excluded_by_packing=tried)
            if admissible:
                unresolved.append([length,start,admissible])
            else:
                tried.append([length,start])
    return dict(length=None,upper=unresolved[0][0] if unresolved else bottom-1,earlier_unresolved=unresolved)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--crossings', nargs='+', type=int, default=[3,4,5,6])
    parser.add_argument('--donors',nargs='+',type=int,default=[20,30,49,59,69,73])
    parser.add_argument('--bottom',type=int,default=80)
    parser.add_argument('--through', action='store_true',
                        help='Count nonterminal return runs instead of individual crossings.')
    parser.add_argument('--colour',type=int,choices=[0,1],help='Fix both endpoint colours as for an even-length target.')
    args=parser.parse_args()
    donors=json.loads((MILESTONES/'248-rooted-arm-capacity/parents.json').read_bytes())['rows']
    suffix='' if args.colour is None else '-colour'+str(args.colour)
    output=HERE/(('returns' if args.through else 'crossings')+suffix+'.json')
    rows=json.loads(output.read_bytes()) if output.exists() else {}
    for row in donors:
        i=row['donor_index']
        if i not in args.donors:
            continue
        for k in args.crossings:
            result=record(row,k,args.bottom,args.through,args.colour)
            rows.setdefault(str(i),{})[str(k)]=result
            print(i,k,result['length'],result['upper'],flush=True)
            output.write_text(json.dumps(rows,separators=(',',':'))+'\n')

if __name__=='__main__':
    main()
