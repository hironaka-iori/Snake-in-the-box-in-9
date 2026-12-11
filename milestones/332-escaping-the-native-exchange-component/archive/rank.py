"""Compare aligned far occupations against every longest native return and arm tip choice."""
from collections import Counter
from hashlib import sha256
import gzip
import json
from placements import HERE,M,PRIOR,bits,project,read


def labels(f):
    return [v for v in range(256) if (f>>v)&1]


def compressed(path,value):
    path.write_bytes(gzip.compress(json.dumps(value,separators=(',',':')).encode(),mtime=0))


def candidates(long,short,a,b):
    fixed=set(a+b+short)
    blocked=fixed|{v^1<<j for v in fixed for j in range(8)}
    stable_int=bits(a[1:-1]+b[1:-1]+short[1:-1])
    short_tips=bits([short[0],short[-1]])
    for i,p in enumerate(long):
        if blocked.isdisjoint(p):
            yield i,stable_int|bits(p[1:-1]),short_tips|bits([p[0],p[-1]])


def main():
    archive=read(HERE/'far-alignments.json.gz')
    ref=read(M/'330-lengthening-two-returns/sources/return-witness-191-18.json')['vertices']
    ref_f=bits(v-256 for v in ref if v>=256)
    assert sum(int(row['far_hex'],16)==ref_f for row in archive)==1
    bank=read(M.parent/'work/bank9.json')
    a,b=read(PRIOR/'census.json')['fixed']
    long=read(PRIOR/'maximum-59.json.gz')
    short,=read(PRIOR/'maximum-18.json.gz')
    results={}
    full={}
    for plus in ([],[42],[193],[42,193]):
        group='none' if not plus else '+'.join(map(str,plus))
        fixed_a=([42] if 42 in plus else [])+a
        fixed_b=([193] if 193 in plus else [])+b
        options=list(candidates(long,short,fixed_a,fixed_b))
        near=len(fixed_a)+len(fixed_b)+len(short)+36
        need=193-near
        ranked=[]
        for j,row in enumerate(archive):
            f=int(row['far_hex'],16)
            occupied=f.bit_count()
            best=(1000,1000,1000)
            choices=[]
            minimum_loss=256
            for i,ban,tips in options:
                loss=(ban&f).bit_count()
                if loss<minimum_loss:
                    minimum_loss=loss
                add=max((tips&~f).bit_count(),need-(occupied-loss))
                score=(loss+add,loss,add)
                if score<best:
                    best=score
                    choices=[i]
                elif score==best:
                    choices.append(i)
            ranked.append(dict(far_id=j,edits=best[0],compulsory_mirror_deletions=best[1],
                               minimum_mirror_deletions_over_all_longs=minimum_loss,
                               minimum_insertions=best[2],long_ids=choices,far_size=occupied))
        ranked.sort(key=lambda r:(r['edits'],r['compulsory_mirror_deletions'],-r['far_size'],r['far_id']))
        full[group]=ranked
        ref_id=next(j for j,r in enumerate(archive) if int(r['far_hex'],16)==ref_f)
        high=[r for r in ranked if r['far_id']!=ref_id][:8]
        results[group]=dict(native_size=near,required_far=need,long_options=len(options),
                    reference=next(r for r in ranked if r['far_id']==ref_id),
                    minimum_mirror_deletion_counts=sorted(Counter(r['minimum_mirror_deletions_over_all_longs']
                                                          for r in ranked).items()),
                    score_counts=sorted(Counter(r['edits'] for r in ranked).items()),
                    best_other=[])
        options={i:(ban,tips) for i,ban,tips in options}
        for r in high:
            row=archive[r['far_id']]
            f=int(row['far_hex'],16)
            i=r['long_ids'][0]
            ban,tips=options[i]
            placement=row['placed']
            seq=project(bank[placement['record']]['vertex_sequence'],placement['images'],placement['shift'])
            assert bits(v-256 for v in seq if v>=256)==f
            results[group]['best_other'].append(dict(**r,records=row['donors'],placement=placement,
                         example_long=i,required_far_deletions=[v+256 for v in labels(ban&f)],
                         missing_return_mirrors=[v+256 for v in labels(tips&~f)],
                         far_vertices=[v+256 for v in labels(f)],placed_parent=seq))
        print(group,len(options),sum(1 for r in ranked if r['edits']==ranked[0]['edits']),
              [(r['far_id'],r['edits'],r['compulsory_mirror_deletions'],r['minimum_insertions'],
                r['records'][:4],r['example_long']) for r in results[group]['best_other'][:3]],flush=True)
    compressed(HERE/'all-ranks.json.gz',full)
    (HERE/'best-far.json').write_text(json.dumps(results,separators=(',',':'))+'\n')


if __name__=='__main__':main()
