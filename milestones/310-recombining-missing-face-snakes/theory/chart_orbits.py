"""Generate the complete stabiliser of a saturated seven-dimensional template."""
from itertools import permutations


def act(mask, word):
    for low, shift in word:
        change = (mask ^ (mask >> shift)) & low
        mask ^= change ^ (change << shift)
    return mask


def stabiliser(cube, mask):
    active = [i for i,e in enumerate(cube.edge_counts(mask)) if e]
    unused = [j for j in range(7) if j not in active]
    def flip(i):
        return cube.low[i],1<<i
    def swap(i,j):
        if i>j:i,j=j,i
        return (cube.full^cube.low[i])&cube.low[j],(1<<j)-(1<<i)
    # On the unused axes membership changes exactly with parity.
    # Their even translations and arbitrary permutations fix the template.
    words = [(flip(unused[0]),flip(j)) for j in unused[1:]]
    words += [(swap(i,j),) for i,j in zip(unused,unused[1:])]
    for perm in permutations(active):
        current=active[:]; trans=[]
        for i,j in enumerate(perm):
            k=current.index(j)
            if i!=k:
                trans.append(swap(active[i],active[k]))
                current[i],current[k]=current[k],current[i]
        for bits in range(1<<len(active)):
            word=tuple(trans+[flip(i) for j,i in enumerate(active) if bits>>j&1])
            other=act(mask,word)
            if other==cube.full^mask:word+=(flip(unused[0]),)
            elif other!=mask:continue
            if word:words.append(word)
    assert all(act(mask,w)==mask for w in words)
    return words


def quotient(candidates, words):
    unseen=set(candidates)
    while unseen:
        first=min(unseen);unseen.remove(first)
        orbit=[first]
        for v in orbit:
            for w in words:
                t=act(v,w)
                if t in unseen:
                    unseen.remove(t);orbit.append(t)
        yield first,len(orbit)
