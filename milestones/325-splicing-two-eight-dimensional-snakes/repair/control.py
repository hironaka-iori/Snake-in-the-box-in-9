"""Recover a 159-edge path through a genuine outside vertex after one donor-site omission."""
from repair import HERE,host_for,read,save,solve


data=read(HERE.parent/'rare-results.json')
w=next(iter(data['cases'].values()))['witness']
host=host_for(data['labels']['donor-20'],395,128)
assert set(w['vertices'])<=host and w['edges']==159
omitted=w['vertices'][35]
out=solve(host,set(w['vertices'])-{omitted},7)
assert out['maximum']==159 and len(out['outside_sites'])==1
save(HERE/'control.json',dict(rank=395,shift=128,old_index=35,old_vertex=omitted,**out))
print(out['maximum'],out['outside_sites'],out['checked_pairs'])
