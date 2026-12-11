"""Find the nearest short-tip change to the placed 191-edge witness at state 73."""
from collections import deque
import gzip
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ROUND = HERE.parent


def read(path):
    return json.loads(path.read_bytes())


def main():
    from_transfer = read(HERE / "transfers.json")["archive_matches"]["records-any/73"][0]
    path = from_transfer["ordered_vertices"]
    seed = read(ROUND / "geometry/catalogue.json")["records-any"]["ordered_vertices"]
    far = {v for v in path if v >= 256}
    native = set(path)-far
    seed_far = {v for v in seed if v >= 256}
    data = json.loads(gzip.decompress((ROUND / "geometry/iterations/records-any.json.gz").read_bytes()))
    replay = runpy.run_path(str(ROUND / "geometry/iterations/replay.py"))
    pairs = replay["stored_masks"](data)
    masks = [sum(1<<v for v in a|b) for a,b in pairs]
    short_tips = data["states"][73]["ports"][1]
    neighbours = [j for j,m in enumerate(masks) if (m^masks[73]).bit_count() == 2]
    parent = {73: None}
    pending = deque([73])
    distance = {73: 0}
    while pending:
        i = pending.popleft()
        for j,m in enumerate(masks):
            if j not in parent and (m^masks[i]).bit_count() == 2:
                parent[j] = i
                distance[j] = distance[i]+1
                pending.append(j)
    assert len(parent) == len(data["states"]) == 1044
    changed = [i for i,s in enumerate(data["states"]) if s["ports"][1] != short_tips]
    nearest_distance = min(distance[i] for i in changed)
    nearest = [i for i in changed if distance[i] == nearest_distance]
    assert nearest == [304] and parent[304] == 164 and parent[164] == 73

    def edits(chain):
        out = []
        for a,b in zip(chain,chain[1:]):
            old = frozenset.union(*pairs[a])
            new = frozenset.union(*pairs[b])
            removed, = old-new
            added, = new-old
            out.append(dict(source=a, target=b, removed=removed, added=added))
        return out

    from_root = [73]
    while from_root[-1]:
        from_root.append(data["states"][from_root[-1]]["parent"])
    assert len(from_root)-1 == data["states"][73]["depth"]
    fixed = {v for k,r in data["root_native_runs"].items() if int(k) not in data["movable_runs"]
             for v in r}
    next_set = fixed | frozenset.union(*pairs[304])
    pins = {256+v for group in data["states"][304]["ports"] for v in group}
    horizontal = {445^(1<<j) for j in range(8)} & far
    assert pins-far == {445} and horizontal == {317,413,444,447,509}
    assert 427 in far and 171 in next_set
    assert {171^(1<<j) for j in range(8)} & next_set == {169,187}
    assert native-next_set == {180,185}
    assert (185).bit_count()%2 == 1 and (180).bit_count()%2 == 0
    assert not (427 in horizontal) and all(not v.bit_count()%2 for v in horizontal|{427})
    nearest_three = sorted(i for i in changed if distance[i] == 3)
    assert nearest_three == [166,359,410,475,476,477]
    excluded = read(ROUND / "closure/results.json")
    port_class = [i for i,s in enumerate(data["states"]) if s["ports"] == data["states"][304]["ports"]]
    cert_ids = [[166,304],[251,410,585]]
    assert sorted(cert_ids[0]+cert_ids[1]) == port_class
    for ids in cert_ids:
        assert any(r["family"] == "records-any" and r["ids"] == ids and r["minimum"] == 192
                   and r["status"] == "excluded" for r in excluded)
    import sys
    sys.path.insert(0, str(ROUND / "audit"))
    blocked = runpy.run_path(str(ROUND / "audit/far_edits.py"))["blocked"]
    candidates = {}
    for i in [304] + nearest_three:
        a = fixed | frozenset.union(*pairs[i])
        p = sorted(256+v for group in data["states"][i]["ports"] for v in group)
        forced = blocked(a | set(p)) & far
        native_removed = native-a
        counts = []
        for parity in (0,1):
            eligible = {v for v in far-forced if v.bit_count()%2 == parity
                        and any((v^t).bit_count() == 1 for t in p)}
            dp = {0:0}
            for v in eligible:
                touched = sum(1<<j for j,t in enumerate(p) if (v^t).bit_count() == 1)
                for seen, kept in list(dp.items()):
                    if not seen & touched:
                        dp[seen|touched] = max(dp.get(seen|touched,0),kept+1)
            capacity_bound = sum(v.bit_count()%2 == parity for v in forced)+len(eligible)-max(dp.values())
            parity_bound = 4-sum(v.bit_count()%2 == parity for v in native_removed)
            counts.append(max(capacity_bound,parity_bound))
        route = [i]
        while route[-1] != 73:
            route.append(parent[route[-1]])
        candidates[i] = dict(shortest_route=edits(route[::-1]), required_new_far_sites=sorted(set(p)-far),
                             forbidden_old_far_sites=sorted(forced), omitted_old_native_sites=sorted(native_removed),
                             far_omissions_by_parity=counts,far_removals_at_least=sum(counts),
                             far_additions_at_least=sum(counts)+1)
    out = dict(archive_191_index=20, state=73, vertices=path,
        all_unordered_pairs=from_transfer["pairs_checked"], return_ports=data["states"][73]["ports"],
        minimum_native_exchanges_from_root=edits(from_root[::-1]),
        far_removed_from_root=sorted(seed_far-far), far_added_to_root=sorted(far-seed_far),
        neighbours=neighbours, minimum_distance_changing_short_tips=nearest_distance,
        closest_states_changing_short_tips=nearest, shortest_route_to_304=edits([73,164,304]),
        nearest_through_three=candidates, state_304_joint_tip_class=port_class,
        state_304_joint_tip_class_excluded_192=cert_ids,
        state_304=dict(ports=data["states"][304]["ports"],far_required_additions=sorted(pins-far),
            far_site_forbidden_by_native_171=427,old_far_horizontal_neighbours_of_445=sorted(horizontal),
            target_192_even_far_removals_at_least=5, target_192_odd_far_removals_at_least=3,
            target_192_far_removals_at_least=8,target_192_far_additions_at_least=9))
    (HERE/"state73.json").write_text(json.dumps(out,separators=(",",":"))+"\n", encoding="ascii")
    print(out["minimum_native_exchanges_from_root"], neighbours, out["shortest_route_to_304"])


if __name__ == "__main__":
    main()
