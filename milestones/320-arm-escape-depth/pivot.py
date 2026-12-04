"""Fit two prescribed rooted arms by identifying subsets of their axes."""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent


def relabel(vertex, target_axes):
    return sum(1 << axis for bit, axis in enumerate(target_axes) if vertex >> bit & 1)


def profiles(arm, dimension, shared):
    """Store only vertices whose private weight is zero or one."""
    shared_mask = sum(1 << axis for axis in shared)
    private_mask = ((1 << dimension) - 1) ^ shared_mask
    layers = [set(), set()]
    for vertex in arm[1:]:
        private_weight = (vertex & private_mask).bit_count()
        if private_weight <= 1:
            image = sum(1 << bit for bit, axis in enumerate(shared) if vertex >> axis & 1)
            layers[private_weight].add(image)
    return layers


def by_weight(points, rank):
    return tuple(sum(vertex.bit_count() == k for vertex in points) for k in range(rank + 1))


def configurations(arm, dimension, rank):
    universe = set(range(1 << rank))
    result = []
    for axes in combinations(range(dimension), rank):
        zero, one = profiles(arm, dimension, axes)
        closed = zero | {vertex ^ (1 << bit) for vertex in zero for bit in range(rank)}
        allowed_zero = universe - (closed | one)
        allowed_one = universe - zero
        counts = tuple(by_weight(points, rank) for points in (zero, one, allowed_zero, allowed_one))
        result.append((axes, zero, one, allowed_zero, allowed_one, counts))
    return result


def fits_counts(left, right):
    for supplied, available in ((left[0], right[2]), (left[1], right[3]),
                                (right[0], left[2]), (right[1], left[3])):
        if any(a > b for a, b in zip(supplied, available)):
            return False
    return True


def literal_witness(first, second, ambient, share_a, share_b, mapping):
    images_a = tuple(range(8))
    images_b = dict(zip(share_b, (share_a[i] for i in mapping)))
    for axis in range(8):
        if axis not in images_b:
            images_b[axis] = 8 + len(set(images_b.values()) - set(images_a))
    images_b = tuple(images_b[i] for i in range(8))
    joined = list(reversed(first)) + [relabel(v, images_b) for v in second[1:]]
    if max(images_b) >= ambient or len(set(joined)) != len(joined):
        raise ValueError("Invalid dimension or repeated vertex")
    for j, vertex in enumerate(joined):
        for i, other in enumerate(joined[:j]):
            if ((vertex ^ other).bit_count() == 1) != (j == i + 1):
                raise ValueError("Invalid induced adjacency")
    return dict(first_axis_images=images_a, second_axis_images=images_b,
                pivot_vertex=0, edges=len(joined) - 1, vertices=joined)


def decide(first, second, ambient):
    rank = max(0, 16 - ambient)
    left_configs = configurations(first, 8, rank)
    right_configs = configurations(second, 8, rank)
    counts = Counter()
    maps = list(permutations(range(rank)))
    answer = dict(dimension=ambient, required_rank=rank,
                  shared_set_pairs=len(left_configs) * len(right_configs),
                  bijections_per_pair=len(maps))
    for share_a, _, _, allow_zero, allow_one, count_a in left_configs:
        for share_b, zero_b, one_b, _, _, count_b in right_configs:
            if not fits_counts(count_a, count_b):
                counts["rejected_by_weight"] += 1
                continue
            counts["passed_weight"] += 1
            for mapping in maps:
                counts["literal_bijections"] += 1
                if (all(relabel(x, mapping) in allow_zero for x in zero_b)
                    and all(relabel(x, mapping) in allow_one for x in one_b)):
                    answer["witness"] = literal_witness(first, second, ambient, share_a, share_b, mapping)
                    answer["counts"] = dict(counts)
                    return answer
    answer["counts"] = dict(counts)
    return answer


def normalise(path, end):
    if end:
        path = path[::-1]
    return [v ^ path[0] for v in path]


def holes(points):
    return sorted(set(range(256)) - set(points) -
                  {x ^ (1 << bit) for x in points for bit in range(8)})


def empty_faces(arm, rank):
    return [axes for axes in combinations(range(8), rank)
            if all(x & ~sum(1 << i for i in axes) for x in arm[1:])]


def shape(path):
    word = [v ^ w for v, w in zip(path, path[1:])]
    def encode(steps):
        labels = {}
        return tuple(labels.setdefault(x, len(labels)) for x in steps)
    return min(encode(word), encode(reversed(word)))


def main():
    def read(relative):
        return json.loads((HERE.parent / relative).read_bytes())
    rows = read("248-rooted-arm-capacity/parents.json")["rows"]
    carlson = next(row["path"] for row in rows if row["donor_index"] == 20)
    classifications = []
    details = {}
    for row in rows:
        if row["edges"] != 96:
            continue
        for first_end in (0, 1):
            a = normalise(carlson, first_end)
            for second_end in (0, 1):
                b = normalise(row["path"], second_end)
                decisions = []
                for ambient in range(12, 17):
                    decisions.append(decide(a, b, ambient))
                    if "witness" in decisions[-1]:
                        break
                if decisions[0].get("witness") or "witness" not in decisions[-1]:
                    raise ValueError("Minimum dimension not bracketed")
                classifications.append(dict(donor=row["donor_index"], carlson_end=first_end,
                                            donor_end=second_end, minimum=ambient,
                                            obstruction=decisions[-2], construction=decisions[-1]))
                if row["donor_index"] == 73:
                    for name, arm in ((f"20-{first_end}", a), (f"73-{second_end}", b)):
                        details[name] = dict(holes=holes(arm[1:]), empty_pairs=empty_faces(arm,2),
                                             empty_triples=empty_faces(arm,3))
    cores = [v["middle"] for v in read("282-eight-dimensional-middle-in-the-full-cube/geometry.json").values()]
    core91 = read("284-unrestricted-93-edge-middle/decisions.json")["central-91"]["core"]
    overlaps = []
    for core in cores + [core91]:
        overlaps.append([i for i in range(len(carlson)-len(core)+1) if shape(carlson[i:i+len(core)]) == shape(core)])
    audit = read("249-long-parent-joins/audit98.json")
    endpoint_witnesses = read("276-partners-of-optimal-arms/endpoint-results.json")
    from hashlib import sha256
    source = HERE.parent / "248-rooted-arm-capacity/parents.json"
    shares_input = sha256(source.read_bytes()).hexdigest() == audit["inputs"]["milestones/248-rooted-arm-capacity/parents.json"]
    same_shapes = {key:shape(result["parent"]) == shape(carlson) for key,result in endpoint_witnesses.items()}
    summary = Counter(case["minimum"] for case in classifications)
    report = dict(roots="0 first listed endpoint, 1 last listed endpoint", carlson_donor=20,
                  counts=summary, classifications=classifications, empty_face_and_hole_data=details,
                  five_96_nonroot_holes={row["donor_index"]:[holes(normalise(row["path"], k)[1:]) for k in (0,1)]
                                        for row in rows if row["donor_index"] in (30,49,59,69,73)},
                  excluded_core_occurrences=dict(round282=overlaps[:-1], round284_central91=overlaps[-1]),
                  round249_verified_source_hash=shares_input, round276_same_parent=same_shapes,
                  holes_of_full_carlson=holes(carlson))
    if not shares_input or not all(same_shapes.values()):
        raise ValueError("Parent mismatch with endpoint evidence")
    (HERE / "pivot.json").write_text(json.dumps(report, separators=(",", ":")) + "\n")
    print(dict(summary), "core matches", sum(map(len, overlaps)))


if __name__ == "__main__":
    main()
