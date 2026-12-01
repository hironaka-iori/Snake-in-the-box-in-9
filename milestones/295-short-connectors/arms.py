"""Maximise two independently inherited, trimmable tails around each shortest connector."""
from collections import defaultdict
from bisect import bisect_left
import argparse
import json

from connectors import HERE, closure

BIT = [1 << i for i in range(512)]
HOOD = [BIT[v] | sum(BIT[w] for w in closure.cube.NEAR[v]) for v in range(512)]


class Donors:
    def __init__(self, runs, include_190):
        self.paths = {tag:p for tag,p,_ in closure.records(9)[0]}
        if include_190:
            shorter = {tag:p for tag,(dim,p) in closure.donors().items()
                       if dim==9 and tag.startswith("190-")}
            assert len(shorter)==1042
            for path in shorter.values():
                assert len(path)==191 and min(path)>=0 and max(path)<512
                closure.cube.verify(path)
            self.paths.update(shorter)
        self.words = {tag:tuple(closure.edges(p)) for tag,p in self.paths.items()}
        patterns = {closure.signature(closure.edges(order))[0]
                    for run in runs for order in (run,run[::-1])}
        prefix_length = min(map(len,patterns))
        lengths = defaultdict(set)
        for pattern in patterns:
            lengths[pattern[:prefix_length]].add(len(pattern))
        self.matches = defaultdict(list)
        self.continuations = {}
        self.scan_windows=all(len(p)<=3 for p in patterns)
        if self.scan_windows:
            return
        for tag,word in self.words.items():
            for i in range(len(word)-prefix_length+1):
                prefix,_ = closure.signature(word[i:i+prefix_length])
                for length in lengths.get(prefix,()):
                    if length==0:
                        continue  # Every donor vertex matches a one-vertex anchor.
                    if i+length>len(word):
                        continue
                    pattern,axes=closure.signature(word[i:i+length])
                    if pattern in patterns:
                        self.matches[pattern].append((tag,i,axes))

    def outward_words(self, run):
        """Index complete outward words by their axes relative to the matched anchor."""
        target = closure.signature(closure.edges(run))[0]
        if target in self.continuations:
            return self.continuations[target]
        length = len(run)-1
        sources = {}
        for reverse in (False,True):
            match = run[::-1] if reverse else run
            pattern = closure.signature(closure.edges(match))[0]
            if self.scan_windows:
                matches=((tag,i,()) for tag,word in self.words.items()
                         for i in range(len(word)-length+1)
                         if not length or closure.signature(word[i:i+length])[0]==pattern)
            else:
                matches=self.matches[pattern]
            for tag,i,_ in matches:
                word = self.words[tag]
                oriented = word[:i+length][::-1] if reverse else word[i:]
                if len(oriented)==length:
                    continue
                axes = bytes(dict.fromkeys(oriented))
                labels = bytes.maketrans(axes,bytes(range(len(axes))))
                outward = bytes(oriented[length:]).translate(labels)
                sources.setdefault(outward,(tag,i,reverse))
        words = sorted(sources)
        # Any prefix of a longer indexed word has an identical set of partial
        # maps through its own length. The longer representative covers both.
        words = [w for j,w in enumerate(words) if j+1==len(words) or not words[j+1].startswith(w)]
        self.continuations[target] = words,[sources[w] for w in words]
        return self.continuations[target]


class Tails:
    def __init__(self, run, opposite, donors, suffix=None, eligible=None, all_connectors=0):
        # The specified run starts at the connector and ends at the free end.
        self.run = run[-suffix:] if suffix else run
        self.donors = donors
        self.parent = [-1]
        self.children = [{}]
        self.tip = [run[-1]]
        self.size = [0]
        self.mask = [0]
        self.source = [None]
        blocked = 0
        for v in opposite:
            blocked |= HOOD[v]
        if suffix:
            for v in run[:len(run)-len(self.run)]:
                blocked |= HOOD[v]
            words,sources = donors.outward_words(self.run)
            _,axes = closure.signature(closure.edges(self.run))
            self.extend_words(0,b"",0,len(words),axes,blocked,all_connectors,eligible,words,sources)
            return
        for reverse in (False, True):
            matched = run[::-1] if reverse else run
            pattern, axes = closure.signature(closure.edges(matched))
            for name, i, source_axes in donors.matches.get(pattern, ()):
                word = donors.words[name]
                mapping = dict(zip(source_axes, axes))
                outward = word[:i][::-1] if reverse else word[i+len(run)-1:]
                self.extend(0, outward, 0, mapping, blocked, (name, i, reverse))

    def extend_words(self,node,prefix,lo,hi,axes,blocked,alive,eligible,words,sources):
        i = lo
        while i<hi:
            word = words[i]
            if len(word)==len(prefix):
                i+=1
                continue
            axis=word[len(prefix)]
            next_prefix=prefix+bytes((axis,))
            end=bisect_left(words,prefix+bytes((axis+1,)),i+1,hi)
            fixed=axis<len(axes)
            choices=(axes[axis],) if fixed else sorted(set(range(9))-set(axes))
            for image in choices:
                v=self.tip[node] ^ (1<<image)
                live=alive & eligible[v]
                if (blocked & BIT[v]) or not live:
                    continue
                child=len(self.tip)
                self.children[node][v]=child
                self.children.append({})
                self.parent.append(node)
                self.tip.append(v)
                self.size.append(len(next_prefix))
                self.mask.append(self.mask[node] | BIT[v])
                self.source.append(sources[i])
                self.extend_words(child,next_prefix,i,end,axes if fixed else (*axes,image),
                                  blocked,live,eligible,words,sources)
            i=end

    def extend(self, node, word, i, mapping, blocked, source):
        if i == len(word):
            return
        axis = word[i]
        choices = (mapping[axis],) if axis in mapping else sorted(set(range(9))-set(mapping.values()))
        for image in choices:
            v = self.tip[node] ^ (1 << image)
            if blocked & BIT[v]:
                continue
            child = self.children[node].get(v)
            if child is None:
                child = len(self.tip)
                self.children[node][v] = child
                self.children.append({})
                self.parent.append(node)
                self.tip.append(v)
                self.size.append(i+1)
                self.mask.append(self.mask[node] | BIT[v])
                self.source.append(source)
            new_axis = axis not in mapping
            if new_axis:
                mapping[axis] = image
            self.extend(child, word, i+1, mapping, blocked, source)
            if new_axis:
                del mapping[axis]

    def witness(self, node):
        source = self.source[node]
        tail = []
        while node:
            tail.append(self.tip[node])
            node = self.parent[node]
        tail.reverse()
        if source is None:
            return tail, None
        name, i, reverse = source
        path = self.donors.paths[name]
        run_length = len(self.run)
        part = (path[i-len(tail):i+run_length][::-1] if reverse
                else path[i:i+run_length+len(tail)])
        target = self.run + tail
        old_word, axes = closure.signature(closure.edges(part))
        new_word, mapped = closure.signature(closure.edges(target))
        assert old_word==new_word and len(part)==len(target)
        mapping=dict(zip(axes,mapped))
        mapping.update(zip(sorted(set(range(9))-set(axes)),sorted(set(range(9))-set(mapped))))
        perm=[mapping[j] for j in range(9)]
        translation=target[0] ^ sum(1 << perm[j] for j in range(9) if part[0] & (1<<j))
        assert closure.affine(part,closure.edges(part),perm,translation)==target
        return tail, dict(donor=name,anchor_index=i,anchor_vertices=run_length,reverse=reverse,
                          perm=perm,translation=translation)


def optimise(pair, occurrences, seed, donors, suffix=None):
    a,b = [seed[lo:hi+1] for lo,hi in pair["blocks"]]
    if pair["left_order"]=="reverse":
        a = a[::-1]
    if pair["right_order"]=="reverse":
        b = b[::-1]
    all_connectors=(1<<len(occurrences))-1
    eligible=[all_connectors]*512
    if suffix:
        for j,(_,inside) in enumerate(occurrences):
            for v in inside:
                for prohibited in (v,*closure.cube.NEAR[v]):
                    eligible[prohibited] &= ~(1<<j)
    if suffix is not None and suffix<=4:
        from stream_arms import pair_result
        return pair_result(a,b,occurrences,donors,suffix)
    left = Tails(a[::-1], b, donors,suffix,eligible,all_connectors)
    right = Tails(b, a, donors,suffix,eligible,all_connectors)
    sizes = [len(left.tip),len(right.tip)]
    # Store one bit per prefix on the smaller side, ranked from longest to shortest.
    swap = sizes[0] < sizes[1]
    if swap:
        left,right = right,left
    rank = sorted(range(len(right.tip)),key=lambda j:-right.size[j])
    bits_at = [0]*512
    for index,node in enumerate(rank):
        mask = right.mask[node]
        while mask:
            bit=mask & -mask
            bits_at[bit.bit_length()-1] |= 1 << index
            mask -= bit
    all_right = (1<<len(rank))-1
    right_clear = []
    for v in range(512):
        conflict = bits_at[v]
        for w in closure.cube.NEAR[v]:
            conflict |= bits_at[w]
        right_clear.append(all_right ^ conflict)
    jobs = []
    for shape, inside in occurrences:
        free = all_right
        forbidden = 0
        for v in inside:
            free &= right_clear[v]
            forbidden |= HOOD[v]
        jobs.append((shape,inside,forbidden,free))
    best = [(-1,0,0) for _ in jobs]

    def visit(node,compatible):
        if node:
            compatible &= right_clear[left.tip[node]]
        for k,(_,_,forbidden,free) in enumerate(jobs):
            if left.mask[node] & forbidden:
                continue
            common = free & compatible
            j = rank[(common & -common).bit_length()-1]  # The empty tail always survives.
            score = left.size[node] + right.size[j]
            if score > best[k][0]:
                best[k] = (score,node,j)
        for child in left.children[node].values():
            visit(child,compatible)

    visit(0,all_right)
    result=[]
    for (shape,inside,_,_), (score,l,r) in zip(jobs,best):
        x, map_x = left.witness(l)
        y, map_y = right.witness(r)
        if swap:
            x,y,map_x,map_y=y,x,map_y,map_x
        path=x[::-1]+a+inside+b+y
        closure.cube.verify(path)
        assert len(path)==len(a)+len(b)+len(inside)+score
        result.append(dict(shape=shape,interior=inside,edges=len(path)-1,
                           tail_lengths=[len(x),len(y)],path=path,donor_maps=[map_x,map_y]))
    return sizes,result


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("starts",nargs="*",type=int)
    parser.add_argument("--include-190",action="store_true",
                        help="Use both the 190-edge and 191-edge donor archives for each tail")
    parser.add_argument("--suffix",type=int,help="Require only the last N vertices at each free end to match its donor")
    args=parser.parse_args()
    if args.suffix is not None and args.suffix<1:
        parser.error("The anchor must have at least one vertex.")
    data=json.loads((HERE/"connectors.json").read_bytes())
    by_pair=defaultdict(list)
    for key,c in data["classes"].items():
        for occurrence in c["occurrences"]:
            by_pair[occurrence["pair"]].append((key,occurrence["interior"]))
    seed=closure.donors()["changed-9"][1]
    label="arms-mixed" if args.include_190 else "arms"
    if args.suffix:
        label+=f"-suffix{args.suffix}"
    out=HERE/(label+".jsonl")
    rows={r["pair"]:r for r in map(json.loads,out.read_bytes().splitlines())} if out.exists() else {}
    runs={tuple(seed[a:b+1]) for pair in data["pairs"].values() for a,b in pair["blocks"]}
    if args.suffix:
        runs={order[-args.suffix:] for run in runs for order in (run,run[::-1])}
    donors=Donors(runs,args.include_190)
    for key,pair in data["pairs"].items():
        if key in rows or (args.starts and pair["start"] not in args.starts):
            continue
        counts,result=optimise(pair,by_pair[key],seed,donors,args.suffix)
        best=max(result,key=lambda r:r["edges"],default=None)
        row=dict(pair=key,start=pair["start"],tail_counts=counts,best=best,
                 decisions=[{k:r[k] for k in ("shape","interior","edges","tail_lengths")} for r in result])
        if best and best["edges"]>=191:
            row["record_witnesses"]=[r for r in result if r["edges"]>=191]
        rows[key]=row
        with out.open("a",encoding="utf8") as f:
            f.write(json.dumps(row,separators=(",",":"))+"\n")
        print(key,counts,"best",best["edges"] if best else None,flush=True)
    per_start={}
    for row in rows.values():
        start=row["start"]
        if row["best"] and (start not in per_start or row["best"]["edges"]>per_start[start]["edges"]):
            per_start[start]=dict(row["best"],pair=row["pair"])
    maximum=max(per_start.values(),key=lambda r:r["edges"],default=None)
    (HERE/(label+"-best.json")).write_text(json.dumps(dict(covered_pairs=sorted(rows),by_start=per_start,
        maximum=maximum),separators=(",",":"))+"\n",encoding="utf8")


if __name__=="__main__":
    main()
