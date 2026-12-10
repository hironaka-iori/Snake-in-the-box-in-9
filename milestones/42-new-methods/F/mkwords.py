"""words.txt: the 52 bank Q4 light words, then their radius-1 edit neighbours (substitute, insert or
delete one letter), deduplicated up to axis relabelling + reversal. Only words that use all 4 axes are kept.
The multigraph c is the actual SAT parameter; words with equal canonical c are also deduplicated."""
import collections
def canon(w):
    best=None
    for s in (w,w[::-1]):
        lab={}; o=''.join(str(lab.setdefault(ch,len(lab))) for ch in s)
        best=o if best is None or o<best else best
    return best
def cgraph(w):
    # canonical light multigraph under the B4 action (axis perm x translation): brute force over 24 perms x 16 masks
    import itertools
    fib=[0]
    for a in w: fib.append(fib[-1]^(1<<int(a)))
    edges=[(fib[i],fib[i+1]) for i in range(len(w))]
    best=None
    for p in itertools.permutations(range(4)):
        def mp(f): return sum(((f>>i)&1)<<p[i] for i in range(4))
        for m in range(16):
            key=tuple(sorted(tuple(sorted((mp(a)^m,mp(b)^m))) for a,b in edges))
            ends=tuple(sorted((mp(fib[0])^m,mp(fib[-1])^m)))
            k=(key,ends)
            if best is None or k<best: best=k
    return best
bank=[l.split()[0] for l in open('bank_words.txt')]
out=[]; seenc=set()
def push(w,tag):
    if len(set(w))<4: return
    g=cgraph(w)
    if g in seenc: return
    seenc.add(g); out.append((canon(w),tag))
for w in bank: push(w,'bank')
for w in bank:
    for i in range(len(w)+1):
        for a in '0123':
            push(w[:i]+a+w[i:],'ins')
    for i in range(len(w)):
        push(w[:i]+w[i+1:],'del')
        for a in '0123':
            if a!=w[i]: push(w[:i]+a+w[i+1:],'sub')
with open('words.txt','w') as f:
    for w,t in out: f.write(f"{w} {t}\n")
print(len(out), collections.Counter(t for _,t in out))
