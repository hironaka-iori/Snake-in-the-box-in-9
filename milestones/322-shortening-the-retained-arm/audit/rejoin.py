"""Re-embed long connector intervals from the Q8/Q9 banks and rebuild the shorter opposite arm freely."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import json
import sys

HERE=Path(__file__).resolve().parent
M=HERE.parents[1]
sys.path.insert(0,str(M/'312-lifting-a-donor-interval/lifts'))
from four_more import source

N=[sum(1<<(v^(1<<a)) for a in range(8)) for v in range(256)]
ALL=(1<<256)-1
SWAP=[sum(1<<v for v in range(256) if not v & (1<<a)) for a in range(8)]


def word(p):
    return [(v^w).bit_length()-1 for v,w in zip(p,p[1:])]


def normal(w):
    d={}
    return bytes(d.setdefault(q,len(d)) for q in w)


def runs(p,axis):
    w=word(p)
    stops=[-1,*[i for i,x in enumerate(w) if x==axis],len(w)]
    return [p[a+1:b+1] for a,b in zip(stops,stops[1:])]


def library(banks,minimum):
    words=set()
    refs=json.loads((M/'248-rooted-arm-capacity/parents.json').read_bytes())['rows']
    for p in [r['path'] for r in refs]:
        w=word(p)
        words.add(min(normal(w),normal(w[::-1])))
    for bank in banks.values():
        for p in bank:
            for axis in range(9):
                for part in runs(p,axis):
                    if len(part)>minimum:
                        w=word(part)
                        words.add(min(normal(w),normal(w[::-1])))
    trie={}
    for w in sorted(words):
        for orient in (w,w[::-1]):
            for j in range(len(orient)-minimum+1):
                t=trie
                for c in normal(orient[j:]):
                    t=t.setdefault(c,{})
    return trie,len(words)


def adjacent(mask):
    result=0
    for axis,lo in enumerate(SWAP):
        bit=1<<axis
        result|=((mask&lo)<<bit)|((mask&~lo)>>bit)
    return result


def reachable(root,mask):
    seen=1<<root
    while True:
        new=seen|(adjacent(seen)&mask)
        if new==seen:
            return seen
        seen=new


def check(p):
    assert len(set(p))==len(p) and all(0<=v<512 for v in p)
    for j,v in enumerate(p):
        assert all(((v^p[i]).bit_count()==1)==(i+1==j) for i in range(j))


class Join:
    def __init__(self,low,p0,p1,minimum,trie,cap,free_connector=False):
        self.best=low
        self.p0=p0
        self.p1=p1
        self.minimum=minimum
        self.trie=trie
        self.cap=cap
        self.free_connector=free_connector
        self.counts=Counter()
        self.lengths=Counter()
        self.witness=None

    def free(self,held,path,available,goal):
        self.counts['terminal_nodes']+=1
        if self.counts['terminal_nodes']>self.cap:
            raise TimeoutError
        size=len(self.p0)+len(self.p1)+len(held)+len(path)-1
        root=path[-1]
        if size>self.best and (goal is None or root==goal):
            join,tail=(held,path) if goal is None else (path,held)
            combined=self.p0+[v+256 for v in join]+self.p1+[v+256 for v in tail]
            check(combined)
            self.best=size
            self.witness=combined
            if size>=192:
                raise StopIteration
        if root==goal or size+available.bit_count()<=self.best:
            return
        reach=reachable(root,available)
        if (goal is not None and not reach>>goal&1) or size+reach.bit_count()-1<=self.best:
            return
        active=N[root]&available
        while active:
            bit=active&-active
            active^=bit
            path.append(bit.bit_length()-1)
            self.free(held,path,available&~(N[root]|bit),goal)
            path.pop()

    def run(self):
        native=set(self.p0+self.p1)
        a,b,c=self.p0[-1],self.p1[0],self.p1[-1]
        if self.free_connector:
            forbidden=(native-{c})|{v for v in range(256) if min((v^a).bit_count(),(v^b).bit_count())<=1}
            launch=c
            goal=b
            root=a
            reserved={a,b}
        else:
            forbidden=(native-{a,b})|{v for v in range(256) if (c^v).bit_count()<=1}
            launch=a
            goal=None
            root=c
            reserved={c}
        if launch in forbidden or (not self.free_connector and b in forbidden):
            return
        allowed=ALL^sum(1<<v for v in native-reserved)
        stack=[(self.trie,launch,[launch],(),0)]
        seen=set()
        while stack:
            node,v,p,mapped,used=stack.pop()
            if self.free_connector or v==b:
                if len(p)>self.minimum and tuple(p) not in seen:
                    self.counts['connectors']+=1
                    self.lengths[len(p)-1]+=1
                    seen.add(tuple(p))
                    written=sum(1<<x for x in p)
                    self.free(p,[root],allowed & ~((1<<root)|written|adjacent(written)),goal)
                if not self.free_connector:
                    continue
            for x,child in node.items():
                assigned=x<len(mapped)
                bits=[mapped[x]] if assigned else [j for j in range(8) if not (used>>j)&1]
                for j in bits:
                    w=v^(1<<j)
                    if w not in forbidden:
                        stack.append((child,w,p+[w],mapped if assigned else mapped+(j,),used|(1<<j)))
            self.counts['library_nodes']+=1


def main():
    ap=ArgumentParser()
    ap.add_argument('--source',type=int,default=895)
    ap.add_argument('--axis',type=int,default=6)
    ap.add_argument('--minimum',type=int,default=70)
    ap.add_argument('--cap',type=int,default=150000)
    ap.add_argument('--bank',choices=('near190','records'),default='near190')
    ap.add_argument('--free-connector',action='store_true')
    args=ap.parse_args()
    banks={s:source(s,0,c)[2] for s,c in (('records',131),('near190',1042))}
    trie,n=library(banks,args.minimum)
    parts=runs(banks[args.bank][args.source],args.axis)
    assert len(parts)==4
    best=len(banks[args.bank][args.source])-1
    result=dict(source=args.source,library_banks={s:len(x) for s,x in banks.items()},library_shapes=n,
                minimum_library_arm=args.minimum,free_connector=args.free_connector,cap=args.cap,axis=args.axis,variants={})
    def project(v):
        low=(1<<args.axis)-1
        return (v&low)|((v>>1)&~low)
    for side in (0,1):
        for middle in (0,1):
            native=[list(map(project,x)) for x in parts[side::2]]
            for d0 in (0,1):
                for d1 in (0,1):
                    q=native[middle][::1-2*d0]
                    p=native[1-middle][::1-2*d1]
                    search=Join(best,q,p,args.minimum,trie,args.cap,args.free_connector)
                    status='complete'
                    try:
                        search.run()
                    except TimeoutError:
                        status='capped'
                    except StopIteration:
                        status='witness'
                    best=search.best
                    key='-'.join(map(str,(side,middle,d0,d1)))
                    result['variants'][key]=dict(status=status,counts=search.counts,lengths=search.lengths)
                    if search.witness:
                        result['best_witness']=search.witness
                    if status=='witness':
                        (HERE.parent/'longer-snake.json').write_text(json.dumps(dict(edges=best,vertices=search.witness))+'\n')
                        break
                if best>=192:
                    break
            if best>=192:
                break
        if best>=192:
            break
    result['best']=best
    mode='terminal' if args.free_connector else 'middle'
    output=HERE/f'rejoin-{args.bank}-{args.source}-{args.axis}-{mode}-min{args.minimum}.json'
    output.write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(best,Counter(r['status'] for r in result['variants'].values()),
          sum(r['counts'].get('connectors',0) for r in result['variants'].values()),
          max(r['counts'].get('terminal_nodes',0) for r in result['variants'].values()),flush=True)


if __name__=='__main__':
    main()
