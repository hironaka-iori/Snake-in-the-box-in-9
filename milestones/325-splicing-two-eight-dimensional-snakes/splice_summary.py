"""Summarise the completed placements and explicitly retain open thresholds."""
from search import HERE,read,save


def rows(name):
    return list(read(HERE/(name+'-results.json'))['cases'].values())


if __name__=='__main__':
    seven=rows('seven')
    positive=max((r for r in seven if 'witness' in r),key=lambda r:r['witness']['edges'])
    edge=positive['witness']['edges']
    boundary=[r for r in seven if r['target']==edge+1]
    assert len(boundary)==21 and all(r['rank_end']==5040 and not r['successful_frames'] for r in boundary)
    self_rows=rows('self')
    sparse=[r for f in HERE.glob('rare*-results.json') for r in read(f)['cases'].values()]
    attained=max(r['witness']['edges'] for r in self_rows+sparse if 'witness' in r)
    cutoff=min(r['target'] for r in self_rows if r['rank_end']==40320 and not r['successful_frames'])
    mixed=rows('wide')
    result=dict(seven_to_eight=dict(maximum=edge,pair=[positive['a'],positive['b']],
        positions=21*645120,candidates_at_next=sum(r['candidate_frames'] for r in boundary),
        search_states_at_next=sum(r['states'] for r in boundary)),
        carlson_self=dict(lower=attained,upper=cutoff-1,
            completed_negative_thresholds=sorted(r['target'] for r in self_rows if r['rank_end']==40320 and not r['successful_frames']),
            partial={str(r['target']):r['rank_end'] for r in self_rows if r['rank_end']<40320},
            sparse_completed=[dict(overlap=[r.get('minimum_full_overlap',1),r['maximum_full_overlap']],
                placements=r['candidate_frames'],maximum=r['witness']['edges']) for r in sparse if r['rank_end']==40320]),
        mixed=dict(partner_sequences_in_ledger=len(read(HERE/'wide-results.json')['labels'])-1,
            catalogue_pairs=read(HERE/'wide-results.json')['catalogue_pairs'],
            excluded_at_192=[r['b'] for r in mixed if r['target']==192 and r['rank_end']==40320 and not r['successful_frames']],
            minimum_overlap={r['b']:min(map(int,r['histogram'])) for r in mixed if r['rank_end']==40320}),
        control_191=rows('control')[0]['successful_frames'])
    save(HERE/'splice-summary.json',result)
