"""Lift changed projected walks across two-coordinate folds and extend both ends."""
import argparse
from collections import defaultdict
from itertools import combinations
import json
import random

from escape import HERE, PREV, archives, bridges, closure, latest, read
from bridge import parent


class Equations:
    """Index zero is a reference sheet for pinned vertices."""
    def __init__(self):
        self.parents = [0]
        self.difference = [0]
        self.history = []

    def root(self, site):
        change = 0
        while self.parents[site] != site:
            change ^= self.difference[site]
            site = self.parents[site]
        return site, change

    def equate(self, a, b, value):
        u, x = self.root(a)
        v, y = self.root(b)
        if u == v:
            return x ^ y == value
        u, v = sorted((u, v))
        self.parents[v] = u
        self.difference[v] = x ^ y ^ value
        self.history.append(v)
        return True

    def restore(self, length):
        while len(self.history) > length:
            v = self.history.pop()
            self.parents[v] = v
            self.difference[v] = 0


class Lift:
    def __init__(self, mask, dimension=9):
        self.mask = mask
        self.quotient = [min(v, v ^ mask) for v in range(1 << dimension)]
        self.neighbours = [sorted({self.quotient[v ^ (1 << k)] for k in range(dimension)})
                           for v in range(1 << dimension)]
        self.at = defaultdict(list)
        self.reps = [0]
        self.system = Equations()

    def append(self, rep, predecessor, pinned=False, successor=0):
        eq = self.system
        index = len(self.reps)
        eq.parents.append(index)
        eq.difference.append(0)
        mark = len(eq.history)
        fibre = self.quotient[rep]
        ok = not pinned or eq.equate(0, index, 0)
        # Only these fibres can duplicate the new vertex or create a cube edge.
        for tip in (predecessor, successor):
            if tip and self.quotient[self.reps[tip]] not in self.neighbours[fibre]:
                ok = False
        for site in [fibre, *self.neighbours[fibre]] if ok else ():
            for old in self.at.get(site, ()):
                diff = self.reps[old] ^ rep
                d, e = diff.bit_count(), (diff ^ self.mask).bit_count()
                same, other = (d == 1, e == 1) if old in (predecessor, successor) else (d > 1, e > 1)
                if not same and not other or same != other and not eq.equate(old, index, int(other)):
                    ok = False
                    break
            if not ok:
                break
        if not ok:
            eq.restore(mark)
            eq.parents.pop()
            eq.difference.pop()
            return None
        self.reps.append(rep)
        self.at[fibre].append(index)
        return mark

    def undo(self, mark):
        self.at[self.quotient[self.reps.pop()]].pop()
        self.system.restore(mark)
        self.system.parents.pop()
        self.system.difference.pop()

    def lift(self, order, cuts):
        components = {j: self.system.root(j) for j in order}
        clauses = []
        for entries, forbidden in cuts:
            if len(entries) != len(forbidden):
                continue
            assignment = {}
            for j, v in zip(entries, forbidden):
                delta = self.reps[j] ^ v
                if delta not in (0, self.mask):
                    break
                comp, shift = components[j]
                bit = int(bool(delta)) ^ shift
                if comp == 0 and bit or comp in assignment and assignment[comp] != bit:
                    break
                if comp:
                    assignment[comp] = bit
            else:
                if not assignment:
                    return None
                clauses.append(assignment)

        def allow(bad, values):
            if not bad:
                return values
            clause = min(bad, key=len)
            if not clause:
                return None
            key = next(iter(clause))
            for bit in (1-clause[key], clause[key]):
                rest = [{k:v for k,v in term.items() if k != key}
                        for term in bad if key not in term or term[key] == bit]
                answer = allow(rest, dict(values) | {key:bit})
                if answer is not None:
                    return answer
            return None

        solution = allow(clauses, {})
        if solution is None:
            return None
        free = {comp for comp, _ in components.values()} - {0}
        p = [self.reps[j] ^ (self.mask if solution.get(c, 0) ^ s else 0)
             for j in order for c,s in [components[j]]]
        return p, len(free)


def source_path(name, bridge):
    if name == "donor":
        p, lo, hi = parent()
        p = p[:]
        p[p.index(48, lo, hi+1)] = bridge
    elif name == "repair":
        p = next(r["path"] for r in map(json.loads, (PREV/"repair.jsonl").read_bytes().splitlines())
                 if r.get("length") == 185)
    else:
        p = read(HERE/(name+".json"))["bridges"][str(bridge)]["best"]["path"]
    core = bridges()[bridge]
    for q in (p, p[::-1]):
        for i in range(len(q)-len(core)+1):
            if q[i:i+len(core)] == core:
                return q, i, i+len(core)-1
    raise ValueError((name, bridge))


def prefix_cuts(bridge, snapshot):
    result = {"left": set(), "right": set()}
    for cat, old in archives().values():
        for key,r in cat.items():
            if key in snapshot or old[key]["status"] in ("excluded","capacity"):
                for e in r["examples"]:
                    if e["bridge"] == bridge:
                        result[e["side"]].add(tuple(e["tail"]))
    return {s: sorted(values) for s,values in result.items()}


def run_case(backbone, a, b, mask, max_depth, limit, cuts):
    tree = Lift(mask)
    record = dict(root_free_components=None, nodes=0, finished=True, best=None, best_escaped=None)
    for i,v in enumerate(backbone):
        if tree.append(v, i, a <= i <= b) is None:
            return record
    order = list(range(1,len(backbone)+1))
    record["root_free_components"] = len({tree.system.root(i)[0] for i in order}-{0})
    rng = random.Random(mask+len(backbone))
    def grow(left, right, right_only):
        if record["nodes"] >= limit:
            record["finished"] = False
            return
        record["nodes"] += 1
        edges = len(order)-1
        for name in ("best","best_escaped"):
            if record[name] and record[name]["edges"] >= edges:
                continue
            banned = []
            if name == "best_escaped":
                li = order[:a+left][::-1]
                ri = order[b+left+1:]
                banned = [(arm[:len(t)],t) for arm,terms in [(li,cuts["left"]),(ri,cuts["right"])] for t in terms]
            result = tree.lift(order, banned)
            if result:
                path, c = result
                closure.cube.verify(path)
                record[name] = dict(path=path, edges=edges, left=left, right=right,
                                    escaped=not any(set(t)<=set(path) for terms in cuts.values() for t in terms),
                                    free_components=c)
                assert name == "best" or record[name]["escaped"]
        if left+right == max_depth:
            return
        for side in ([1] if right_only else [0,1]):
            tip = order[-1] if side else order[0]
            steps = tree.neighbours[tree.reps[tip]][:]
            rng.shuffle(steps)
            for v in steps:
                mark = tree.append(v, tip)
                if mark is None:
                    continue
                if side:
                    order.append(len(tree.reps)-1)
                else:
                    order.insert(0,len(tree.reps)-1)
                grow(left + (side==0), right + side, side)
                order.pop(-1 if side else 0)
                tree.undo(mark)
                if not record["finished"]:
                    return
    grow(0,0,False)
    return record


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("source")
    ap.add_argument("bridge", type=int)
    ap.add_argument("--trims",default="0,2,4,6")
    ap.add_argument("--gain",type=int,default=2)
    ap.add_argument("--nodes",type=int,default=600)
    ap.add_argument("--output",required=True)
    args = ap.parse_args()
    p,a,b = source_path(args.source,args.bridge)
    cuts_used = sorted(k for k,r in latest(HERE/"prefix-191.jsonl").items() if r["status"]=="excluded")
    cuts = prefix_cuts(args.bridge, set(cuts_used))
    dest = HERE/args.output
    done = {(tuple(r["trim"]),r["mask"]) for r in map(json.loads,dest.read_bytes().splitlines())} if dest.exists() else set()
    trims = list(map(int,args.trims.split(",")))
    with dest.open("a",encoding="utf8") as f:
        for total in trims:
            for left in sorted({0,total//2,total}):
                right = total-left
                q = p[left:len(p)-right]
                if left>a or len(p)-right<=b: continue
                for x,y in combinations(range(9),2):
                    mask = (1<<x)|(1<<y)
                    if ((left,right),mask) in done: continue
                    row = run_case(q,a-left,b-left,mask,total+args.gain,args.nodes,cuts)
                    row.update(source=args.source,bridge=args.bridge,mask=mask,trim=[left,right],
                               backbone=q,certified_prefixes=cuts_used,depth=total+args.gain,node_limit=args.nodes)
                    print(json.dumps(row,separators=(",",":")),file=f,flush=True)
                    if row["best"] and row["best"]["edges"]>=192:
                        print("192 or longer",mask,flush=True)
                        return
                print(left,right,flush=True)


if __name__ == "__main__":
    main()
