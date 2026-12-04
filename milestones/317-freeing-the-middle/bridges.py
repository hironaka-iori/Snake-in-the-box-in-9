"""Rebuild two disjoint open intervals of a known induced path in full."""
from collections import Counter
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
M = HERE.parent
sys.path.insert(0, str(M / '315-rebuilding-inverse-donors/search'))
from forward import records
sys.path.insert(0, str(M / '314-releasing-an-arm-vertex/inverse'))
from controls import catalogue, verify_path


def members(bits):
    while bits:
        first = bits & -bits
        yield first.bit_length()-1
        bits ^= first


class Cube:
    def __init__(self, n):
        self.n = n
        self.total = (1 << (1 << n))-1
        self.odd = sum(1 << v for v in range(1 << n) if v.bit_count() % 2)
        self.axes = [(1 << b, sum(1 << v for v in range(1 << n) if not v & (1 << b)))
                     for b in range(n)]
        self.neighbours = [sum(1 << (v ^ (1 << b)) for b in range(n)) for v in range(1 << n)]

    def closed(self, bits):
        result = bits
        for shift, zeros in self.axes:
            result |= ((bits & zeros) << shift) | ((bits & ~zeros) >> shift)
        return result

    def parity_bound(self, sites, s, t):
        odd = (sites & self.odd).bit_count()
        even = sites.bit_count()-odd
        a, b = s.bit_count()%2, t.bit_count()%2
        if a != b:
            return 2*min(even, odd)-1
        return 2*min(even-(a==0), odd-(a==1))

    def block_bound(self, block, entry, exit):
        # A biconnected block of degree two is a cycle with just two routes.
        if all((self.neighbours[v] & block).bit_count()==2 for v in members(block)):
            front=1 << entry
            seen=front
            distance=0
            while not front & (1 << exit):
                front=self.closed(front) & block & ~seen
                seen |= front
                distance+=1
            return block.bit_count()-distance
        return self.parity_bound(block, entry, exit)

    def route(self, allowed, s, t):
        """Block chain on the unique route between endpoint nodes in the block-cut tree."""
        if s ^ t in (1 << k for k in range(self.n)):
            return (1 << s)|(1 << t), 0, 1
        number = {}; low = {}; edges = []; blocks = []
        def visit(v, parent):
            number[v] = low[v] = len(number)
            for w in members(self.neighbours[v] & allowed):
                if w == parent:
                    continue
                if w in number:
                    if number[w] < number[v]:
                        low[v] = min(low[v],number[w]); edges.append((v,w))
                    continue
                edges.append((v,w)); visit(w,v)
                low[v] = min(low[v],low[w])
                if low[w] >= number[v]:
                    group = 0
                    while True:
                        a,b = edges.pop(); group |= (1 << a)|(1 << b)
                        if (a,b)==(v,w):
                            break
                    blocks.append(group)
        visit(s,-1)
        if t not in number:
            return 0, 0, -1
        incident = {v:[] for v in number}
        for i, block in enumerate(blocks):
            for v in members(block):
                incident[v].append(i)
        todo = [s]; seen = {s}; pred = {}; seen_blocks = set()
        for v in todo:
            if t in seen:
                break
            for i in incident[v]:
                if i in seen_blocks:
                    continue
                seen_blocks.add(i)
                for w in members(blocks[i]):
                    if w not in seen:
                        seen.add(w); todo.append(w); pred[w]=(v,i)
        support = mandatory = bound = 0
        w=t
        while w != s:
            v,i=pred[w]; block=blocks[i]
            if self.neighbours[v] & (1 << w):
                block=(1 << v)|(1 << w); best=1
            else:
                best=self.block_bound(block,v,w)
            support |= block; bound += best
            if v!=s:
                mandatory |= 1 << v
            w=v
        return support,mandatory,bound


def search(cube, q, chart, target, cap):
    (l,r),(a,b)=chart
    pairs=((q[l],q[r]),(q[a],q[b]))
    total_fixed_edges = len(q)-1-(r-l)-(b-a)
    fixed = sum(1 << x for x in q[:l+1]+q[r:a]+q[b:]) | (1 << q[a])
    allowed=[]
    for s,t in pairs:
        ends=(1 << s)|(1 << t)
        allowed.append((cube.total & ~cube.closed(fixed & ~ends)) | ends)
    while True:
        rows=[cube.route(mask,s,t) for mask,(s,t) in zip(allowed,pairs)]
        if any(bound<0 for _,_,bound in rows):
            return ('disconnected',0,0,None)
        changed=False
        for i in range(2):
            s,t=pairs[i]; ends=(1 << s)|(1 << t)
            reduced=rows[i][0] & (~cube.closed(rows[1-i][1]) | ends)
            changed |= reduced!=allowed[i];allowed[i]=reduced
        if not changed:break
    upper = total_fixed_edges+sum(row[2] for row in rows)
    common=pairs[0][1]==pairs[1][0]
    # Internal sites are disjoint. Each chosen path also uses both its ends.
    upper=min(upper,total_fixed_edges+(allowed[0]|allowed[1]).bit_count()-2+int(common))
    if upper<target:
        return ('bound',upper,0,None)
    first,second=sorted(range(2),key=lambda i:allowed[i].bit_count())
    pieces=[None,None]; states=0; answer=None
    def explore(i, u, t, usable, path, length_fixed, other_bound):
        nonlocal states, answer
        states+=1
        if states>cap or answer:
            return
        if u==t:
            pieces[i]=path
            if i==second:
                if length_fixed+len(path)-1>=target:
                    answer=q[:l]+pieces[0][:-1]+q[r:a]+pieces[1]+q[b+1:]
                return
            blocked=cube.closed(sum(1 << x for x in path[1:-1]))
            s2,t2=pairs[second]; ends=(1 << s2)|(1 << t2)
            usable2=(allowed[second]&~blocked)|ends
            next_fixed=length_fixed+len(path)-1
            if next_fixed+cube.parity_bound(usable2,s2,t2)>=target:
                explore(second,s2,t2,usable2,[s2],next_fixed,0)
            return
        usable |= 1 << u
        if length_fixed+len(path)-1+other_bound+cube.parity_bound(usable,u,t)<target:return
        if len(path)%6==0 and usable.bit_count()>=20:
            usable,_,bound=cube.route(usable,u,t)
            if bound<0 or length_fixed+len(path)-1+other_bound+bound<target:return
        options=cube.neighbours[u]&usable
        if options&(1 << t):options=1 << t
        following=usable & ~(cube.neighbours[u]|(1 << u))
        for v in members(options):
            explore(i,v,t,following|(1 << v),path+[v],length_fixed,other_bound)
            if answer or states>cap:return
    s,t=pairs[first]
    explore(first,s,t,allowed[first],[s],total_fixed_edges,rows[second][2])
    return ('witness' if answer else 'cap' if states>cap else 'exhausted',upper,states,answer)


def main(bank,start,stop,target,cap):
    sys.setrecursionlimit(2000)
    dimension,targets,_=catalogue(dict(eight='eight98',even='near190',odd='records')[bank])
    cube=Cube(dimension)
    seen=set();results=[];counts=Counter();witness=None
    for index,row in enumerate(records('new-'+bank)):
        if index<start:continue
        if index>=stop:break
        s,_,_,v=row['target_ports']
        chart=tuple(sorted([(s,v),tuple(row['target_gap'])]))
        assert chart[0][1]<=chart[1][0]
        key=(row['record'],chart)
        if key in seen:continue
        seen.add(key)
        q=row['donor']
        gap=row['release']
        donor_chart=tuple(sorted((tuple(row['interval']),(gap-1,gap+1))))
        def fixed_parts(sequence,intervals):
            (l,r),(a,b)=intervals
            return (sequence[:l+1],sequence[r:a+1],sequence[b:])
        known=targets[row['record']]
        assert fixed_parts(q,donor_chart)==fixed_parts(known,chart)
        status,bound,states,path=search(cube,q,donor_chart,target,cap)
        assert bound>=len(known)-1,(index,bound,len(known))
        counts[status]+=1
        results.append([index,row['record'],chart,status,bound,states])
        if path:
            verify_path(path,dimension)
            assert len(path)-1>=target
            witness=dict(edges=len(path)-1,path=path,record=row['record'],chart=chart)
            if dimension==9 and len(path)>192:
                (HERE/'longer-snake.json').write_text(json.dumps(witness))
            break
    report=dict(bank=bank,start=start,stop=stop,target=target,cap=cap,counts=counts,
                rows=results,witness=witness)
    (HERE/f'{bank}-{start}-{stop}-to{target}-cap{cap}.json').write_text(json.dumps(report,separators=(',',':'))+'\n')
    print(bank,len(seen),counts,witness and witness['edges'])

if __name__=='__main__':
    main(sys.argv[1],*map(int,sys.argv[2:]))
