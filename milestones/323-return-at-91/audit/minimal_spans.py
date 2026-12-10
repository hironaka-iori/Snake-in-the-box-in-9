"""Derive all long spans from directly enumerated native occupancies."""
from collections import Counter, defaultdict
from hashlib import sha256
import json
from native_sets import HERE, N, native_key, ordered_components, read


def build():
    subsets = read(HERE/'native-subsets.json')
    source = read(HERE.parent/'native/geometry-91.json')
    expected = read(HERE.parent/'native/minimal-candidates.json')
    charts = defaultdict(set)
    windows = defaultdict(set)
    for w, row in subsets['windows'].items():
        assert set(row['occupancies']) == set(source['windows'][w]['masks'])
        for hid, arrangements in row['occupancies'].items():
            for a in arrangements:
                charts[hid].add(tuple(a['canonical_ports']))
            windows[hid].add(w)
    observed = defaultdict(lambda: defaultdict(set))
    covered_windows = defaultdict(set)
    for hid, g in subsets['geometries'].items():
        parts = ordered_components(set(g['native']))
        main, small = sorted((p for p in parts if len(p)>1), key=len, reverse=True)
        assert set(charts[hid]) == {tuple(r['ports']) for r in source['masks'][hid]['ports'].values()}
        for ports in charts[hid]:
            tips = sorted(v for v in g['native'] if len(N[v] & set(g['native']))+(v in ports)==1)
            assert source['masks'][hid]['ports'][','.join(map(str,ports))]['tips']==tips
        # Remove the possible singleton endpoints and normalise the two surviving paths.
        main, remaining, _ = native_key(main, small)
        key = sha256(bytes(sorted(main+remaining))).hexdigest()[:24]
        covered_windows[key].update(windows[hid])
        small, = ordered_components(set(remaining))
        for u,other_main_end in ((main[0],main[-1]),(main[-1],main[0])):
            for v,other_small_end in ((small[0],small[-1]),(small[-1],small[0])):
                # The last vertex is in the opposite facet above other_small_end.
                endpoint_parities = {other_main_end.bit_count()%2,(1+other_small_end.bit_count())%2}
                for bridge in range(99):
                    n = len(main)-1 + len(small)-1 + bridge+3
                    if n<193 or (u^v).bit_count()>bridge or (u^v).bit_count()%2!=bridge%2:
                        continue
                    assert len(endpoint_parities)==1+(n%2)
                    q = next(iter(endpoint_parities)) if n%2==0 else 0
                    observed[key][n,q].add((u,v))
    assert set(observed)==set(expected)==set(covered_windows)
    per_target=Counter()
    labelled=[]
    for h, cases in observed.items():
        assert covered_windows[h]==set(expected[h]['windows'])
        external={(r['target'],r['majority']):{tuple(a) for a in r['orientations']} for r in expected[h]['cases'].values()}
        assert dict(cases)==external
        for (n,q),orientations in sorted(cases.items()):
            per_target[n]+=1
            labelled.append(dict(mask=h,target=n,majority=q,orientations=sorted(orientations)))
    summary=dict(windows=len(subsets['windows']),labelled_subsets=subsets['summary']['native_subsets'],
        labelled_charts=subsets['summary']['chart_count'],canonical_occupancies=len(charts),
        canonical_charts=sum(map(len,charts.values())),two_component_occupancies=len(observed),
        minimal_colour_cases=len(labelled),cases_by_length=dict(sorted(per_target.items())),
        selected_donor59_cases=sum('59-5-91' in covered_windows[r['mask']] for r in labelled))
    (HERE/'agreement.json').write_text(json.dumps(summary,indent=2)+'\n',encoding='utf8',newline='\n')
    print(summary)


if __name__=='__main__':
    build()
