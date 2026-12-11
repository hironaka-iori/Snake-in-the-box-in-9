"""Place each complete archived 13-edge return on the prescribed native path."""
from collections import Counter
from itertools import permutations
from pathlib import Path
import gzip
import json
import runpy


HERE = Path(__file__).resolve().parent
M = HERE.parents[1]
OLD = M / "329-moving-a-return-port"


def read(path):
    return json.loads(path.read_bytes())


def mask(vertices):
    return sum(1<<v for v in vertices)


def steps(path):
    return [(a^b).bit_length()-1 for a,b in zip(path,path[1:])]


def word(seq):
    names = {}
    return bytes(names.setdefault(x,len(names)) for x in seq)


def mappings(source, target, axis):
    pairs = dict(zip(steps(source),steps(target)))
    pairs[axis] = 8
    for perm in permutations(sorted(set(range(9))-set(pairs.values()))):
        axes = pairs | dict(zip(sorted(set(range(9))-set(pairs)),perm))
        images = [0]
        for j in range(9):
            images += [x | (1<<axes[j]) for x in images]
        shift = images[source[0]]^target[0]
        if [images[x]^shift for x in source] == target:
            yield [axes[i] for i in range(9)],shift,images


def verify(path):
    assert len(set(path)) == len(path)
    for i,v in enumerate(path):
        assert 0<=v<512
        for j,w in enumerate(path[:i]):
            assert ((v^w).bit_count()==1) == (i==j+1)
    return len(path)*(len(path)-1)//2


def common_intervals(reference, support):
    first = None
    for j,v in enumerate(reference):
        if support>>v & 1:
            if first is None:
                first = j
        elif first is not None:
            yield first,j-1
            first = None
    if first is not None:
        yield first,len(reference)-1


def scan(rows, short, target_sets, fixed_paths):
    orientations = [(p,word(steps(p))) for p in (short,short[::-1])]
    fixed = mask(set().union(*map(set,fixed_paths)))
    full = {k:fixed|a for k,(a,_) in target_sets.items()}
    best = {}
    configurations = Counter()
    complete_runs = set()
    count = Counter()
    holding_three = 0
    holding_main = 0
    best_main = {}
    main_by_terminal = Counter()
    full_native_matches = []
    terminal,main,_ = fixed_paths
    for index,path in enumerate(rows):
        moves = steps(path)
        for i in range(len(moves)-12):
            sig = word(moves[i:i+13])
            matches = [seq for seq,s in orientations if s==sig]
            if not matches:
                continue
            count["windows"] += 1
            if i==0 or i+13==len(moves) or moves[i-1]!=moves[i+13] or moves[i-1] in moves[i:i+13]:
                continue
            count["complete_nonterminal_runs"] += 1
            complete_runs.add(index)
            source = path[i:i+14]
            axis = moves[i-1]
            for seq in matches:
                for axes,shift,images in mappings(source,seq,axis):
                    count["labelled_placements"] += 1
                    near = mask(images[v]^shift for v in path if ((images[v]^shift)>>8)==0)
                    far = mask((images[v]^shift)-256 for v in path if (images[v]^shift)>>8)
                    runs = list(common_intervals(main,near))
                    tails = list(common_intervals(terminal,near))
                    tail_size = max((last-first for first,last in tails), default=-1)
                    best_section = max((last-first for first,last in runs),default=-1)
                    main_by_terminal[best_section,tail_size] += 1
                    if best_section == len(main)-1:
                        holding_main += 1
                    if not fixed & ~near:
                        holding_three += 1
                    for category in ("any_terminal","fixed_terminal"):
                        if category == "fixed_terminal" and tail_size != len(terminal)-1:
                            continue
                        if category in best_main and best_section < best_main[category]["main_edges"]:
                            continue
                        placed = [images[v]^shift for v in path]
                        native_runs = []
                        lower = None
                        for j,v in enumerate(placed+[256]):
                            if v<256 and lower is None:
                                lower=j
                            if v>=256 and lower is not None:
                                native_runs.append((lower,j-1))
                                lower=None
                        for first,last in runs:
                            if last-first<1:
                                continue
                            main_idx = placed.index(main[first])
                            mr = next((a,b) for a,b in native_runs if a<=main_idx<=b)
                            others = [(a,b) for a,b in native_runs if a>0 and b<len(placed)-1
                                      and (a,b)!=mr and (a,b)!=(i,i+13)]
                            if not others:
                                continue
                            rank = (last-first,tail_size,max(b-a for a,b in others))
                            if category in best_main and rank<=tuple(best_main[category]["rank"]):
                                continue
                            best_main[category] = dict(rank=list(rank), main_edges=last-first,
                                target_main_interval=[first,last], native_main_run_path_indices=list(mr),
                                target_terminal_intervals=tails, archive_index=index, source_crossed_axis=axis,
                                source_window_offset=i,target_reversed=seq[0]!=short[0],
                                axis_images=axes,translation=shift,short_ports=[placed[i],placed[i+13]],
                                native_runs=native_runs, other_nonterminal_runs=others,
                                other_nonterminal_port_pairs=[[placed[a],placed[b]] for a,b in others],
                                ordered_vertices=placed,pairs_checked=verify(placed))
                    common = (fixed&near).bit_count()
                    # The 36-site long return is disjoint from all fixed sites.
                    if all(t["rank"][0] > common+36 for t in best.values()) and len(best)==2:
                        continue
                    for scope, options in (("representative21",[21]),("all_348",target_sets)):
                        for k in options:
                            occupied = full[k]
                            shared = (occupied&near).bit_count()
                            extra = (near&~occupied).bit_count()
                            ports = target_sets[k][1]
                            available = (ports & far).bit_count()
                            rank = (shared,-extra,available)
                            if scope == "all_348" and shared==occupied.bit_count():
                                placed=[images[v]^shift for v in path]
                                full_native_matches.append(dict(archive_index=index, source_window_offset=i,
                                    source_crossed_axis=axis,target_reversed=seq[0]!=short[0],
                                    axis_images=axes,translation=shift,long_representative=k,
                                    extra_native=[v for v in range(256) if (near&~occupied)>>v&1],
                                    missing_mirrors=[v+256 for v in range(256) if (ports&~far)>>v&1],
                                    path=placed))
                            if scope in best and rank < tuple(best[scope]["rank"]):
                                continue
                            if scope not in best or rank > tuple(best[scope]["rank"]):
                                configurations[scope] = 0
                            configurations[scope] += 1
                            if configurations[scope] == 1:
                                placed = [images[v]^shift for v in path]
                                best[scope] = dict(rank=list(rank),archive_index=index,source_window_offset=i,
                                    source_crossed_axis=axis,target_reversed=seq[0]!=short[0],
                                    axis_images=axes,translation=shift,long_representative=k,
                                    missing_target_native=[v for v in range(256) if (occupied&~near)>>v&1],
                                    extra_donor_native=[v for v in range(256) if (near&~occupied)>>v&1],
                                    missing_required_mirrors=[v+256 for v in range(256) if (ports&~far)>>v&1],
                                    missing_in_fixed_runs=[[v for v in p if not (near>>v)&1] for p in fixed_paths],
                                    ordered_vertices=placed,pairs_checked=verify(placed))
    for k,b in best.items():
        b["tied_placements_and_target_sets"] = configurations[k]
    return dict(archive_size=len(rows), **count, distinct_donors=len(complete_runs),
                donors_without_complete_return=sorted(set(range(len(rows)))-complete_runs),
                placements_holding_all_three_fixed_intervals=holding_three, placements_holding_complete_main=holding_main,
                all_99_site_matches=full_native_matches,
                maximum_shared_main_with_another_nonterminal_run=best_main,
                main_and_terminal_edge_counts={f"{a},{b}":n for (a,b),n in sorted(main_by_terminal.items())},best=best)


def main():
    short = read(OLD/"longer-short-families.json")["short"]
    fixed_runs = read(OLD/"short-return-73.json")["fixed_runs"]
    fixed_paths = [fixed_runs["0"], fixed_runs["6"], short]
    data = json.loads(gzip.decompress((OLD/"geometry/iterations/records-any.json.gz").read_bytes()))
    replay = runpy.run_path(str(OLD/"geometry/iterations/replay.py"))
    seen = set()
    target_sets = {}
    for i,(a,_) in enumerate(replay["stored_masks"](data)):
        if a not in seen:
            seen.add(a)
            target_sets[i] = (mask(a),mask([short[0],short[-1]]+data["states"][i]["ports"][0]))
    assert len(target_sets)==348 and len(set.union(*map(set,fixed_paths)))==63
    donors = runpy.run_path(str(M/"309-rebuilding-the-missing-face/transplant/scan.py"))["donors"]
    result = {}
    for group in ("records","near190"):
        result[group] = scan(donors(group)[1],short,target_sets,fixed_paths)
        print(group,{k:(v["rank"],v["archive_index"],v["long_representative"]) for k,v in result[group]["best"].items()},
              result[group]["placements_holding_all_three_fixed_intervals"],flush=True)
    (HERE/"short-return-donors.json").write_text(json.dumps(result,separators=(",",":"))+"\n",
                                                 encoding="ascii", newline="\n")


if __name__ == "__main__":
    main()
