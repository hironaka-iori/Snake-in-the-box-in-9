"""Reformat the occupancy census into compact comparison tables."""
import json
from pathlib import Path
from statistics import median
from collections import Counter

HERE=Path(__file__).resolve().parent

def order(items):return sorted((int(k),v) for k,v in items.items())
def bounds(h):
    a=min(map(int,h));b=max(map(int,h))
    return str(a) if a==b else f'{a}–{b}'
def main():
    x=json.loads((HERE/'histograms.json').read_bytes())
    lines=['# Coordinate face occupancy in the actual paths and coil','',
     'A coordinate face of dimension \(d\) is saturated at \(2^{d-1}\) occupied vertices. One short means exactly one fewer vertex. The archive path counts treat cube isometries and path reversal as equivalent. A visit run is a maximal sequence of consecutive vertices inside the face. For an induced path its run lengths are precisely the component sizes of the induced forest in that face. The coil uses cyclic order, so a run may cross the listed endpoint.',
     '', '## Which witnesses attain saturation?', '',
     '| Collection | Edges | Witnesses | Saturated 4-face | Saturated 5-face | Saturated 6-face | Saturated 7-face | Saturated 8-face |',
     '|---|---:|---:|---:|---:|---:|---:|---:|']
    display={'parents248':'Round 248 donors in \(Q_8\)','bank267':'Round 267 donors in \(Q_8\)','historical270':'Historical donors in \(Q_8\)','records':'Archived snakes in \(Q_9\)','published':'Published coil in \(Q_9\)'}
    for g,dims in x.items():
        _,source,edges=g.split('-')
        n=sum(dims['4']['maximum_per_witness'].values())
        hits=[n-dims[str(d)]['saturated_face_count_per_witness'].get('0',0) for d in range(4,9)]
        lines.append('| '+' | '.join(map(str,[display[source],edges,n,*hits]))+' |')
    lines+=['','## Peak occupancy within each witness','',
     'Each entry gives the range of the largest occupied face found within each individual witness. Full counts at every occupancy, including empty faces, appear in the [face histograms](histograms.json).',
     '','| Collection | Edges | \(d=4\) | \(d=5\) | \(d=6\) | \(d=7\) | \(d=8\) |','|---|---:|---:|---:|---:|---:|---:|']
    for g,dims in x.items():
        _,source,edges=g.split('-')
        lines.append('| '+' | '.join(map(str,[display[source],edges,*[bounds(dims[str(d)]['maximum_per_witness']) for d in range(4,9)]]))+' |')
    lines+=['','## Components of the dense faces','',
    'Counts below refer to faces across the specified collection. A component count written as a range summarises all observed values. The full joint component-size partitions, their multiplicities, all per-witness occupancy histograms and an attaining face in each nonempty category are retained in the [literal witness profiles](per-witness.json.gz).',
    '','| Collection | Edges | Face dimension | Saturated faces | Components in a saturated face | Longest run observed | One-short faces | Components in a one-short face | Longest run observed |','|---|---:|---:|---:|---|---:|---:|---|---:|']
    for g,dims in x.items():
        _,source,edges=g.split('-')
        for d in (4,5,6,7,8):
            out=[]
            for v in dims[str(d)]['dense']:
                h=v['component_counts']
                out += [sum(h.values()),bounds(h) if h else '—',max(map(int,v['run_sizes']),default='—')]
            if out[0] or out[3]:lines.append('| '+' | '.join(map(str,[display[source],edges,d,*out]))+' |')
    lines+=['','Loops over free-coordinate masks enumerate all faces exactly once. The occupancy totals were checked against the number of faces and incidence counts per witness. Every input path and every cyclic edge of the coil was verified directly from its vertices. [Enumeration](census.py) · [Overlaps between collections](source-overlap.json)']
    (HERE/'TABLES.md').write_text('\n'.join(lines)+'\n',encoding='utf8')
if __name__=='__main__':main()
