"""Choose local projected paths of independent lengths; encode all interactions between their lifts."""
from collections import defaultdict
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
import sys

HERE = Path(__file__).resolve().parent
RELEASE = next(HERE.parent.glob("290-*"))
sys.path.insert(0, str(RELEASE))
from release import fixed, project, rebuild, save, verify
G = rebuild.geometry


def paths_between(first, last, length, pins, bits):
    def visit(path):
        current = path[-1]
        steps = length + 1 - len(path)
        distance = (current ^ last).bit_count()
        if distance > steps or (steps - distance) % 2:
            return
        if steps == 0:
            yield tuple(path)
            return
        for bit in bits:
            v = current ^ bit
            if v not in path and (v not in pins or v == last and steps == 1):
                yield from visit(path + [v])
    yield from visit([first])


def disjunction(f, literals):
    if len(literals) == 1:
        return literals[0]
    v = f.variable()
    f.clauses.append([-v, *literals])
    f.clauses.extend([[-u, v] for u in literals])
    return v


def require_count(f, literals, threshold):
    if threshold <= 0:
        return
    if threshold > len(literals):
        f.clauses.append([])
        return
    def merge(xs):
        if len(xs) == 1:
            return xs
        split = len(xs) // 2
        left, right = merge(xs[:split]), merge(xs[split:])
        out = []
        for total in range(1, min(threshold, len(xs)) + 1):
            u = f.variable()
            out.append(u)
            for i in range(max(0, total - 1 - len(right)), min(len(left), total - 1) + 1):
                j = total - 1 - i
                clause = [-u]
                if i < len(left):
                    clause.append(left[i])
                if j < len(right):
                    clause.append(right[j])
                f.clauses.append(clause)
        return out
    f.clauses.append([merge(literals)[threshold - 1]])


def encode(data, parity, active, target, min_detours=0):
    q, axis, dim = (data[k] for k in ("q", "axis", "dimension"))
    idx = fixed(len(q), 2, parity)
    pins = {q[i] for i in idx}
    bits = [1 << i for i in range(dim) if i != axis]
    f = G.Formula()
    uses = defaultdict(lambda: defaultdict(list))
    directions = defaultdict(list)
    choices, extended = [], {}
    for j, (lo, hi) in enumerate(zip(idx, idx[1:])):
        routes, longer = [], []
        for extra in ((0, 2) if j in active else (0,)):
            for path in paths_between(q[lo], q[hi], hi-lo+extra, pins, bits):
                literal = f.variable()
                routes.append((literal, path))
                if extra:
                    longer.append(literal)
                for v in path[1:-1]:
                    uses[v][j].append(literal)
                for a, b in zip(path, path[1:]):
                    directions[a, b].append(literal)
        f.clauses.append([v for v, p in routes])
        f.at_most([v for v, p in routes], 1)
        choices.append(routes)
        if longer:
            extended[j] = disjunction(f, longer)

    selected, entry, exitface, cross = {}, {}, {}, {}
    available = pins | set(uses)
    for v in sorted(available):
        if v in pins:
            selected[v] = f.variable()
            f.clauses.append([selected[v]])
        else:
            owners = [disjunction(f, group) for group in uses[v].values()]
            f.at_most(owners, 1)
            selected[v] = disjunction(f, owners)
        a, b, t = f.variable(), f.variable(), f.variable()
        entry[v], exitface[v], cross[v] = a, b, t
        f.clauses.extend([[a,b,-t],[-a,-b,-t],[a,-b,t],[-a,b,t],[-t,selected[v]]])
        if sum((v ^ bit) in pins for bit in bits) > (1 if v in (q[0], q[-1]) else 2):
            f.clauses.append([-t])
    f.clauses.append([-entry[q[0]]])

    used = {}
    for (v, w), members in directions.items():
        use = disjunction(f, members)
        used[v, w] = use
        a, b = exitface[v], entry[w]
        f.clauses.extend([[-use,-a,b],[-use,a,-b],[-use,-cross[v],-cross[w]]])
    for v in sorted(available):
        for bit in bits:
            w = v ^ bit
            if w <= v or w not in available:
                continue
            prefix = [-selected[v], -selected[w]]
            prefix += [used[key] for key in ((v,w), (w,v)) if key in used]
            f.clauses.extend([prefix+[-cross[v]],prefix+[-cross[w]],
                              prefix+[entry[v],entry[w]],prefix+[-entry[v],-entry[w]]])
    flags = list(extended.values())
    require_count(f, flags, min_detours)
    require_count(f, flags + flags + list(cross.values()), target - (len(q)-1))
    return f, choices, entry, cross


def solve(data, parity, active, target, min_detours, seconds, prefix):
    f, choices, entry, cross = encode(data, parity, active, target, min_detours)
    with TemporaryDirectory() as temp:
        scratch = Path(temp)
        cnf, trace = scratch / "detours.cnf", scratch / "detours.lrat"
        digest = f.save(cnf)
        result = dict(parity=parity, active=sorted(active), target=target, min_detours=min_detours,
                      cnf_sha256=digest, variables=f.count, clauses=len(f.clauses),
                      route_counts=[len(c) for c in choices], seconds_limit=seconds)
        cached = HERE / "decisions" / (prefix+".json")
        if cached.exists():
            old = json.loads(cached.read_bytes())
            if old["cnf_sha256"] == digest and old["status"] != "open":
                return old
        try:
            run = subprocess.run([str(G.SOLVER),"-q","--seed=1","--lrat","--no-binary",str(cnf),str(trace)],
                                 capture_output=True, timeout=seconds)
        except subprocess.TimeoutExpired:
            return dict(**result, status="open")
        if run.returncode == 20:
            verifier, trimmer = rebuild.masks.compilers(scratch)
            packed, trimmed = scratch / "raw.gz", scratch / "trim.lrat"
            rebuild.masks.p.joins.archive(trace, packed)
            subprocess.run([str(trimmer),str(len(f.clauses)),str(packed),str(scratch/"spool"),str(trimmed)],
                           capture_output=True, check=True, timeout=120)
            proof = HERE / "proofs" / (digest+".lrat.gz")
            proof.parent.mkdir(exist_ok=True)
            h = rebuild.masks.p.joins.archive(trimmed, proof)
            replay = rebuild.masks.p.check_proof(cnf, proof, verifier)
            return dict(**result,status="excluded",proof=proof.name,raw_sha256=h,replay=replay)
        assert run.returncode == 10
        model = {int(s) for line in run.stdout.splitlines() if line.startswith(b"v ") for s in line.split()[1:]}
        q = data["q"]
        idx = fixed(len(q), 2, parity)
        routes = [next(p for var, p in group if var in model) for group in choices]
        order = [routes[0][0]] + [v for p in routes for v in p[1:]]
        changed = []
        for j, (p, a, b) in enumerate(zip(routes,idx,idx[1:])):
            assert p[0] == q[a] and p[-1] == q[b]
            if len(p)-1 != b-a:
                assert j in active and len(p)-1 == b-a+2
                changed.append(j)
        bit = 1 << data["axis"]
        path = []
        for v in order:
            path.append(v | (bit if entry[v] in model else 0))
            if cross[v] in model:
                path.append(path[-1] ^ bit)
        verify(path)
        assert max(path) < 1 << data["dimension"] and project(path, data["axis"]) == order
        assert len(path)-1 >= target and len(changed) >= min_detours
        return dict(**result,status="witness",length=len(path)-1,detours=changed,path=path)


def run_case(seed, parity, first, stop, target, min_detours, seconds):
    data = json.loads((RELEASE/"seeds.json").read_bytes())[seed]
    n = len(fixed(len(data["q"]), 2, parity))-1
    active = set(range(first, min(stop,n)))
    name = f"{seed}-p{parity}-g{first}-{min(stop,n)}-l{target}-d{min_detours}"
    result = solve(data,parity,active,target,min_detours,seconds,name)
    (HERE / "decisions").mkdir(exist_ok=True)
    save(HERE / "decisions" / (name+".json"), result)
    print(name,result["status"],result.get("length"),result["variables"],result["clauses"],flush=True)
    return result


if __name__ == "__main__":
    run_case(sys.argv[1], *map(int, sys.argv[2:]))
