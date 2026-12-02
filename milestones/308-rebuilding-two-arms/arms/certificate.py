"""Assemble the complete grid cover and its twelve residual certificates."""
import json
from arms import HERE, four
from residual import low_four, visible_key

def read(path):return json.loads(path.read_bytes())

def main():
    donors,*_=four.banks('records')
    assert len(donors)==131 and all(len(q)==192 for q in donors)
    grid=[];ranges=[];deferred=[]
    for f in sorted(HERE.glob('records-145-*-step6-cap200000.json')):
        x=read(f);start,stop=x['range'];ranges+=list(range(start,stop))
        assert x['totals'][0]==(stop-start)*8*126
        assert x['totals'][5]==len(x['capped_charts'])
        assert x['totals'][7][2]==0 and not any(x['totals'][8])
        grid.append(dict(file=f.name,donors=x['range'],charts=x['totals'][0],capped=x['totals'][5]))
        deferred+=x['capped_charts']
    assert sorted(ranges)==list(range(131))
    entries=read(HERE/'capped-grid.json')['entries']
    residual=next(HERE.glob('records-145-0-12*closed.json'));closed=read(residual)
    assert closed['complete_negative'] and closed['totals'][0]==len(entries)==12
    assert closed['totals'][7][2]==0 and not any(closed['totals'][8])
    def words(charts):
        return {visible_key(donors[i][j:j+146],mask) for i,mask,j in charts}
    assert words(deferred)=={visible_key(r['vertices'],15) for r in entries}
    for r in entries:
        assert all(visible_key(r['vertices'],15)==visible_key(donors[i][j:j+146],mask) for i,mask,j in r['charts'])
    assert all(any(j<=k<=j+5 for k in range(0,47,6)) for j in range(42))
    result=dict(donors=len(donors),retained_edges=150,private_axes=4,archive_190_count=1042,archive_191_count=131,
         guaranteed_charts=131*42*126,regular_grid=grid,grid_charts=sum(r['charts'] for r in grid),
         initial_capped=len(deferred),residual_representatives=len(entries),residual_receipt=residual.name,
         unresolved=0,proven_maximum=191,outside_archive_at_190_or_191=0)
    (HERE/'interval-theorem.json').write_text(json.dumps(result,indent=2)+'\n',encoding='ascii')
    print(result['grid_charts'],result['guaranteed_charts'],result['proven_maximum'])

if __name__=='__main__':main()
