"""Join a retained native run to an archived Q8 prefix, then rebuild both ends in all of Q9."""
from argparse import ArgumentParser
from collections import Counter
from time import monotonic
import json
from rejoin import HERE, M, source, runs, check, library, normal, word

ALL=(1<<512)-1
N=[sum(1<<(v^(1<<j)) for j in range(9)) for v in range(512)]
SWAP=[sum(1<<v for v in range(512) if not (v>>a)&1) for a in range(9)]
EVEN=sum(1<<v for v in range(512) if v.bit_count()%2==0)


def expand(mask):
    out=0
    for a,lo in enumerate(SWAP):
        step=1<<a
        out|=((mask&lo)<<step)|((mask&~lo)>>step)
    return out


def reachable(inits,mask):
    seen=inits
    while True:
        grown=seen|(expand(seen)&mask)
        if grown==seen:
            return seen
        seen=grown


def shape(p):
    w=word(p)
    return min(normal(w),normal(w[::-1]))


class Rebuild:
    def __init__(self,best,cap,catalogue=False,through=False,deadline=None):
        self.best=best
        self.cap=cap
        self.counts=Counter()
        self.witness=None
        self.catalogue=catalogue
        self.through=through
        self.deadline=deadline
        self.records={}
        self.placements={}

    def bound(self,root,available,depth):
        floor=min(190,self.best) if self.catalogue else self.best
        if depth+available.bit_count()<=floor:
            return False
        r=reachable(root,available)&available
        if depth+r.bit_count()<=floor:
            return False
        # The two new tails are each alternating. Their joint excess of
        # either colour is at most two.
        n=(r&EVEN).bit_count()
        if depth+min(r.bit_count(),2*min(n,r.bit_count()-n)+2)<=floor:
            return False
        # Each free leaf in the residual graph would be a tip if selected.
        # After choosing a continuation only one neighbour of each old tip
        # may remain. The remaining star bound uses pairwise disjoint sites.
        need=depth+r.bit_count()-floor
        tips=root.bit_count()
        graph=root|r
        left=r
        leaves=0
        while left:
            t=left&-left
            left^=t
            if (N[t.bit_length()-1]&graph).bit_count()<=1:
                leaves|=t
        omitted=max(0,leaves.bit_count()-tips)
        if omitted>=need:
            return False
        marked=r&~leaves
        active=root
        while active:
            t=active&-active
            active^=t
            ns=N[t.bit_length()-1]&marked
            omitted+=max(0,ns.bit_count()-1)
            marked&=~ns
        if omitted>=need:
            return False
        active=marked
        while active:
            t=active&-active
            active^=t
            ns=N[t.bit_length()-1]&marked
            if ns.bit_count()>=3:
                a=ns&-ns
                b=(ns^a)&-(ns^a)
                c=(ns^a^b)&-(ns^a^b)
                marked&=~(a|b|c|t)
                active&=marked
                omitted+=1
                if omitted>=need:
                    return False
        return True

    def visit(self,core,left,right):
        self.counts['free_nodes']+=1
        if self.counts['free_nodes']>self.cap:
            raise TimeoutError
        if self.deadline is not None and self.counts['free_nodes']%1024==1 and monotonic()>=self.deadline:
            raise TimeoutError
        current=len(core)+len(left)+len(right)-1
        need=self.catalogue and current==191 or current>self.best
        path=left[::-1]+core+right if need else []
        if self.through and need:
            portions=runs(path,8)
            if not any(part[0]<256 and core[0] not in part for part in portions[1:-1]):
                return current
        if self.catalogue and current==191:
            sites=tuple(sorted(path))
            if sites not in self.placements:
                key=shape(path)
                check(path)
                self.placements[sites]=(key,path)
                self.records[key]=path
        if current>self.best:
            check(path)
            self.best=current
            self.witness=path
            if current>=192:
                raise StopIteration
        return current

    def extend(self,core,left,right,avail,first):
        length=self.visit(core,left,right)
        a=left[-1] if left else core[0]
        b=right[-1] if right else core[-1]
        roots=(1<<a)|(1<<b) if first else 1<<b
        if not self.bound(roots,avail,length):
            return
        if first:
            self.extend(core,left,right,avail&~N[a],False)
        end=a if first else b
        options=avail&N[end]
        if first:
            options&=~N[b]
        phase=left if first else right
        while options:
            t=options&-options
            options^=t
            phase.append(t.bit_length()-1)
            self.extend(core,left,right,avail&~(t|N[end]),first)
            phase.pop()

    def run(self,p):
        occupied=sum(1<<v for v in p)
        interior=occupied^((1<<p[0])|(1<<p[-1]))
        possible=ALL&~(occupied|expand(interior)|(N[p[0]]&N[p[-1]]))
        self.counts['cores']+=1
        self.extend(p,[],[],possible,True)


def embeddings(p,trie,length):
    free=set(range(256))-(set(p)-{p[-1]})
    stack=[(trie,[p[-1]],(),0)]
    while stack:
        t,w,assigned,used=stack.pop()
        if len(w)==length+1:
            yield p+[v+256 for v in w]
            continue
        u=w[-1]
        for x,child in t.items():
            if x<len(assigned):
                v=u^(1<<assigned[x])
                if v in free:
                    stack.append((child,w+[v],assigned,used))
            else:
                for j in range(8):
                    v=u^(1<<j)
                    if not used>>j & 1 and v in free:
                        stack.append((child,w+[v],assigned+(j,),used|(1<<j)))


def main():
    ap=ArgumentParser()
    ap.add_argument('--source',type=int,default=895)
    ap.add_argument('--axis',type=int,default=6)
    ap.add_argument('--part',type=int,default=3)
    ap.add_argument('--prefix',type=int,default=75)
    ap.add_argument('--trim',type=int,default=0)
    ap.add_argument('--start',type=int,default=0)
    ap.add_argument('--cap',type=int,default=160000)
    ap.add_argument('--bank',choices=('near190','records'),default='near190')
    ap.add_argument('--donor',type=int)
    ap.add_argument('--catalogue',action='store_true')
    ap.add_argument('--through',action='store_true',help='Require a further nonterminal run in the original facet.')
    ap.add_argument('--seconds',type=float,help='Bound the total clock time and preserve the reached orientations.')
    args=ap.parse_args()
    deadline=None if args.seconds is None else monotonic()+args.seconds
    banks={s:source(s,0,c)[2] for s,c in (('records',131),('near190',1042))}
    trie,n=library(banks,args.prefix)
    if args.donor is None:
        sel=banks[args.bank][args.source]
        part=runs(sel,args.axis)[args.part]
        low=(1<<args.axis)-1
        native=[(v&low)|((v>>1)&~low) for v in part]
        stem=f'{args.bank}-{args.source}-{args.axis}-{args.part}'
    else:
        refs=json.loads((M/'248-rooted-arm-capacity/parents.json').read_bytes())['rows']
        native,=[r['path'] for r in refs if r['donor_index']==args.donor]
        stem=f'q8-{args.donor}'
    initial=args.start
    named={shape(p):i for i,p in enumerate(banks['records'])}
    new={}
    known=set()
    labelled={}
    result=dict(input=stem,original_length=len(native)-1,trim=args.trim,prefix=args.prefix,library_shapes=n,limit_per_orientation=args.cap,
                search_floor=args.start,all_191=args.catalogue,require_through=args.through)
    for offset in range(args.trim+1):
        run=native[offset:len(native)-(args.trim-offset)]
        for orient in (0,1):
            p=run[::-1] if orient else run
            runner=Rebuild(initial,args.cap,args.catalogue,args.through,deadline)
            status='complete'
            try:
                for core in embeddings(p,trie,args.prefix):
                    if deadline is not None and monotonic()>=deadline:
                        raise TimeoutError
                    runner.run(core)
            except TimeoutError:
                status='capped'
            except StopIteration:
                status='witness'
            initial=runner.best
            key=f'{offset}-{orient}'
            result[key]=dict(status=status,counts=runner.counts,best=runner.best)
            for signature,path in runner.records.items():
                if signature in named:
                    known.add(named[signature])
                else:
                    new[signature.hex()]=path
            for sites,(signature,path) in runner.placements.items():
                if sites in labelled:
                    labelled[sites]['orientations'].append(key)
                else:
                    labelled[sites]=dict(archive_id=named.get(signature),path=path,orientations=[key])
            if runner.witness:
                result['witness']=runner.witness
            if status=='witness':
                (HERE.parent/'longer-snake.json').write_text(json.dumps(dict(edges=initial,vertices=runner.witness))+'\n')
                break
        if initial>=192:
            break
    result['best']=initial
    if args.catalogue:
        result['archive_records']=sorted(known)
        result['new_191']=new
        result['labelled_191']=list(labelled.values())
    mode='-all' if args.catalogue else ''
    if args.through:
        mode+='-through'
    output=HERE/f'core-{stem}-trim{args.trim}-prefix{args.prefix}-floor{args.start}{mode}.json'
    output.write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(initial,'known',len(known),'new',len(new),[(k,v['status'],v['counts']) for k,v in result.items() if isinstance(v,dict) and 'status' in v],flush=True)


if __name__=='__main__':
    main()
