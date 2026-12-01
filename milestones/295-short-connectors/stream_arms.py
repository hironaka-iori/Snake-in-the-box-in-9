"""Search the exact tail pairing in bounded batches for short donor anchors."""
from bisect import bisect_left
from itertools import islice
from connectors import closure

BIT = [1 << i for i in range(512)]
HOOD = [BIT[v] | sum(BIT[w] for w in closure.cube.NEAR[v]) for v in range(512)]
BATCH = 24576


def mapped_witness(run,tail,source,donors):
    if source is None:
        return None
    name,i,reverse=source
    path=donors.paths[name]
    n=len(run)
    part=path[i-len(tail):i+n][::-1] if reverse else path[i:i+n+len(tail)]
    target=list(run)+list(tail)
    old,axes=closure.signature(closure.edges(part))
    new,mapped=closure.signature(closure.edges(target))
    assert old==new and len(part)==len(target)
    mapping=dict(zip(axes,mapped))
    mapping.update(zip(sorted(set(range(9))-set(axes)),sorted(set(range(9))-set(mapped))))
    perm=[mapping[j] for j in range(9)]
    shift=target[0] ^ sum(1<<perm[j] for j in range(9) if part[0] & (1<<j))
    assert closure.affine(part,closure.edges(part),perm,shift)==target
    return dict(donor=name,anchor_index=i,anchor_vertices=n,reverse=reverse,perm=perm,translation=shift)


class Prefixes:
    def __init__(self,run,other,suffix,donors,eligible,njobs):
        self.run=run[-suffix:]
        self.words,self.sources=donors.outward_words(self.run)
        self.axes=closure.signature(closure.edges(self.run))[1]
        self.eligible=eligible
        self.all_jobs=(1<<njobs)-1
        self.blocked=0
        for v in list(other)+run[:len(run)-len(self.run)]:
            self.blocked |= HOOD[v]

    def walk(self,clear=None,initial=0):
        # The mutable path is valid until the next yield. Only the smaller batch and
        # improved witnesses are copied. No full geometric prefix trie is stored.
        path=[]
        yield path,0,None,self.all_jobs,initial
        words=self.words
        def visit(tip,prefix,lo,hi,axes,mask,live,compatible):
            i=lo
            while i<hi:
                if len(words[i])==len(prefix):
                    i+=1
                    continue
                axis=words[i][len(prefix)]
                following=prefix+bytes((axis,))
                end=bisect_left(words,prefix+bytes((axis+1,)),i+1,hi)
                known=axis<len(axes)
                choices=(axes[axis],) if known else sorted(set(range(9))-set(axes))
                for image in choices:
                    v=tip^(1<<image)
                    valid=live & self.eligible[v]
                    if not valid or self.blocked & BIT[v]:
                        continue
                    available=compatible & clear[v] if clear is not None else compatible
                    if clear is not None and not available:
                        continue
                    path.append(v)
                    occupied=mask | BIT[v]
                    yield path,occupied,self.sources[i],valid,available
                    yield from visit(v,following,i,end,axes if known else (*axes,image),occupied,valid,available)
                    path.pop()
                i=end
        yield from visit(self.run[-1],b"",0,len(words),self.axes,0,self.all_jobs,initial)


def pair_result(a,b,occurrences,donors,suffix):
    njobs=len(occurrences)
    eligible=[(1<<njobs)-1]*512
    for j,(_,inside) in enumerate(occurrences):
        for v in inside:
            for prohibited in (v,*closure.cube.NEAR[v]):
                eligible[prohibited] &= ~(1<<j)
    left=Prefixes(a[::-1],b,suffix,donors,eligible,njobs)
    right=Prefixes(b,a,suffix,donors,eligible,njobs)
    probe=[sum(1 for _ in islice(side.walk(),BATCH+1)) for side in (left,right)]
    small,big=(left,right) if probe[0]<probe[1] else (right,left)
    seen_small=0
    big_count=0
    best=[None]*njobs
    scores=[-1]*njobs
    small_nodes=small.walk()
    while True:
        group=[(tuple(path),mask,source) for path,mask,source,_,_ in islice(small_nodes,BATCH)]
        if not group:
            break
        first_batch=seen_small==0
        seen_small+=len(group)
        group.sort(key=lambda item:-len(item[0]))
        rows=[bytearray((len(group)+7)//8) for _ in range(512)]
        for j,(_,mask,_) in enumerate(group):
            while mask:
                bit=mask & -mask
                rows[bit.bit_length()-1][j>>3] |= 1<<(j&7)
                mask-=bit
        occupied=[int.from_bytes(row,"little") for row in rows]
        del rows
        all_small=(1<<len(group))-1
        clear=[]
        for v in range(512):
            conflict=occupied[v]
            for w in closure.cube.NEAR[v]:
                conflict |= occupied[w]
            clear.append(all_small ^ conflict)
        by_job=[]
        for _,inside in occurrences:
            available=all_small
            for v in inside:
                available &= clear[v]
            by_job.append(available)
        for path,_,source,live,allowed in big.walk(clear,all_small):
            # The first batch contains the empty tail, so every geometrically
            # admissible prefix of the opposite side survives this traversal.
            if first_batch:
                big_count+=1
            while live:
                bit=live & -live
                live-=bit
                k=bit.bit_length()-1
                matches=by_job[k] & allowed
                if matches:
                    index=(matches & -matches).bit_length()-1
                    other,_,parent=group[index]
                    score=len(path)+len(other)
                    if score>scores[k]:
                        scores[k]=score
                        choice=(tuple(path),source,other,parent)
                        best[k]=choice if big is left else (other,parent,tuple(path),source)
    sizes=[big_count,seen_small] if big is left else [seen_small,big_count]
    result=[]
    for (shape,inside),(x,mx,y,my) in zip(occurrences,best):
        path=list(reversed(x))+a+inside+b+list(y)
        closure.cube.verify(path)
        maps=[mapped_witness(left.run,x,mx,donors),mapped_witness(right.run,y,my,donors)]
        result.append(dict(shape=shape,interior=inside,edges=len(path)-1,tail_lengths=[len(x),len(y)],
                           path=path,donor_maps=maps))
    return sizes,result
