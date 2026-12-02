"""Certify how many retained coordinates match in two literal walk intervals."""
import json
from four import HERE, M, banks, key, project, verify


def read(path):
    return json.loads(path.read_bytes())


def signatures(q, n, length):
    # A coordinate is identified by the bit mask of positions at which it flips.
    masks = [0] * n
    for i, (a, b) in enumerate(zip(q, q[1:])):
        masks[(a ^ b).bit_length() - 1] |= 1 << i
    window = (1 << length) - 1
    result = []
    for i in range(len(q) - length):
        masks_at_i = [m >> i & window for m in masks]
        result.append((frozenset(m for m in masks_at_i if m), masks_at_i.count(0)))
    return result


def maximum_matches(donors, target, n, omitted):
    def alignment(length):
        target_windows = signatures(target, n, length)
        for j, donor in enumerate(donors):
            for reverse in (False, True):
                for i, (masks, zeros) in enumerate(signatures(donor[::-1] if reverse else donor, n, length)):
                    for k, (other, absent) in enumerate(target_windows):
                        if len(masks & other) + min(zeros, absent) >= n - omitted:
                            return dict(donor=j, reverse_donor=reverse, donor_offset=i, target_offset=k)
        return None
    low, high = 0, min(len(target), max(map(len, donors)))
    while high - low > 1:
        mid = (low + high) // 2
        if alignment(mid) is None:
            high = mid
        else:
            low = mid
    return dict(edges=low, alignment=alignment(low))


def q8():
    donors, ids, _, _, n = banks('q8')
    source = donors[ids.index(30)]
    published = read(M/'276-partners-of-optimal-arms/input-arms.json')['published']['Carlson']['geometric_vertices']
    chosen = next(x for x in read(HERE/'q8-intervals.json') if x['source'] == 30)
    length, chart = chosen['four']
    a, b = chart['donor_offset'], chart['target_offset']
    ordered = source[::-1] if chart['donor_reversed'] else source
    # Send Carlson axes into the donor frame, and translate both starting corners together.
    axis_map = {v:u for u,v in chart['retained_pairs']}
    omitted = sorted(set(range(n)) - set(axis_map.values()))
    axis_map.update(zip(sorted(set(range(n)) - set(axis_map)), omitted))
    def permute(v):
        return sum(1 << axis_map[k] for k in range(n) if v >> k & 1)
    shift = ordered[a] ^ permute(published[b])
    lifted = [shift ^ permute(v) for v in published]
    mask = sum(1 << k for k in omitted)
    assert project(lifted[b:b+length+1],mask,n)==project(ordered[a:a+length+1],mask,n)
    verify(source,n)
    verify(lifted,n)
    return dict(source_id=30, source_vertices=source, three_axis_maximum=chosen['three'][0],
                four_axis_maximum=length, donor_reversed=chart['donor_reversed'],
                donor_offset=a, target_offset=b, omitted_axes=omitted, target_to_source_axis_map=axis_map,
                translation=shift, carlson_in_donor_frame=lifted)


def main():
    prior=M/'306-joining-interior-segments/colour'
    donor_rows=read(prior/'outside-closure.json')['outside_all']
    donors=[r['vertices'] for r in donor_rows]
    four=read(next(HERE.glob('seven-148-*')))['witnesses']
    older=read(prior/'grow-new189-148-0-7-step1-cap150000-harvest.json')['witnesses']
    previous={key(w['vertices']) for w in older}
    threshold=HERE.parent/'threshold'
    threshold_paths=read(threshold/'167/construction.json')['target_paths']
    literal_paths=[r['vertices'] for r in read(threshold/'literal-165.json')['witnesses']]
    comparisons=[]
    for w in four:
        t=w['vertices']
        if w['edges']!=189 or w['archive'] is not None or key(t) in previous:
            continue
        verify(t,9)
        bounds={j:maximum_matches(donors,t,9,j) for j in (3,4)}
        assert bounds[3]['edges']<148<=bounds[4]['edges']
        comparisons.append(dict(**w, longest_three=bounds[3], longest_four=bounds[4],
                 matches_167=[j for j,s in enumerate(threshold_paths) if key(s)==key(t)],
                 matches_literal_165=[j for j,s in enumerate(literal_paths) if key(s)==key(t)]))
    assert len(comparisons)==4
    seen=previous | {key(r['vertices']) for r in four}
    additional=[]
    for w in read(next(HERE.glob('seven-140-*')))['witnesses']:
        t=w['vertices']
        if w['edges']==189 and w['archive'] is None and key(t) not in seen:
            verify(t,9)
            additional.append(dict(**w,longest_three=maximum_matches(donors,t,9,3),
                   longest_four=maximum_matches(donors,t,9,4),
                   matches_167=[j for j,s in enumerate(threshold_paths) if key(s)==key(t)],
                   matches_literal_165=[j for j,s in enumerate(literal_paths) if key(s)==key(t)]))
    assert len(additional)==3
    for filename, data in [('strict-q8-construction.json',q8()),('strict-q9-constructions.json',comparisons),
                           ('additional-q9-constructions.json',additional)]:
        (HERE/filename).write_text(json.dumps(data,separators=(',',':'))+'\n',encoding='ascii')
    print([(r['longest_three']['edges'],r['longest_four']['edges'],r['matches_167'],r['matches_literal_165']) for r in comparisons])

if __name__=='__main__':
    main()
