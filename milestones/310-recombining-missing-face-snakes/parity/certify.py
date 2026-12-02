"""Independent upward enumeration and verifiable Hamiltonian exclusions for whole parity classes."""
import argparse
import gzip
from hashlib import sha256
import json
from itertools import combinations
import sys
from unrestricted import HERE, M, sources

sys.path.insert(0,str(M/"245-free-endpoint-reconstruction"))
from degree_proofs import augmented_edges,exclusion_tree
sys.path.insert(0,str(M/"300-recutting-188/free"))
from audit_double import replay

N=[sum(1<<(x^1<<j) for j in range(9)) for x in range(512)]


def members(mask):
    while mask:
        b=mask&-mask
        yield b.bit_length()-1
        mask-=b


def permits(t):
    singles=0
    pairs=0
    for v,near in enumerate(N):
        d=(near&t).bit_count()
        if d==1:singles|=1<<v
        elif d==2:pairs|=1<<v
    ends=0
    for v in members(t):
        n=(N[v]&singles).bit_count()
        if n>=2:continue
        peers=0
        for w in members(N[v]&pairs):
            peers|=N[w]&t
        n+=(peers&~(1<<v)).bit_count()
        if n==0:return False
        if n==1:
            ends+=1
            if ends>2:return False
    return True


def main(group,start,stop):
    src=HERE/f"all-{group}-omit-0-{start}-{stop}.json"
    data=json.loads(src.read_bytes())
    assert not data["witness"] and not data["totals"]["hamilton_caps"]
    p=sources(group)
    coverage=set()
    final=set()
    report=[]
    for row in data["families"]:
        i,o=row["source_occurrences"][0]
        a=sum(1<<v for v in p[i][o::2])
        for j,k in row["source_occurrences"]:
            assert a==sum(1<<v for v in p[j][k::2])
            coverage.add((j,k))
        cells={a}
        counts=[]
        pool={1<<v for v in range(512) if v.bit_count()%2==p[i][o].bit_count()%2 and not a>>v&1}
        while cells:
            counts.append(len(cells))
            for mask in cells:
                if 2*mask.bit_count()>=data["target"]:final.add(mask)
            if len(counts)==1:
                pool={u for u in pool if permits(a|u)}
                cells={a|u for u in pool}
            else:
                candidates={s|u for s in cells for u in pool if not s&u}
                cells={s for s in candidates if all((s^b) in cells for b in (1<<v for v in members(s^a))) and permits(s)}
        assert counts==row["degree_survivors_by_additions"]
        report.append(dict(support=hex(a),feasible_by_additions=counts))
    assert coverage=={(i,o) for i in range(start,stop) for o in (0,1)}
    assert len(final)==data["surviving_final_supports"]
    out=HERE/f"certified-{group}-{start}-{stop}-trees.jsonl.gz"
    nodes=0
    with gzip.open(out,"wt",encoding="ascii") as f:
        for mask in sorted(final):
            need=max(0,data["target"]-2*(mask.bit_count()-1))
            assert need in (0,2)
            vertices,edges=augmented_edges(members(mask),need==2)
            tree,stats=exclusion_tree(vertices,edges)
            nodes+=replay(mask,tree,need==2)
            print(json.dumps([hex(mask),need,tree],separators=(",",":")),file=f)
    record=dict(source_sha256=sha256(src.read_bytes()).hexdigest(),trees_sha256=sha256(out.read_bytes()).hexdigest(),
                supports=report,independent_trees=len(final),replayed_nodes=nodes,labelled_covered=len(coverage))
    (HERE/f"certified-{group}-{start}-{stop}.json").write_text(json.dumps(record,separators=(",",":"))+"\n",encoding="ascii")
    print(len(coverage),len(report),len(final),nodes)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("group")
    for a in ("start","stop"):ap.add_argument(a,type=int)
    main(**vars(ap.parse_args()))
