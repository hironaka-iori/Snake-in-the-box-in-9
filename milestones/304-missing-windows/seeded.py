"""Regrow a Q9 arm chosen for its local departures from the 191-edge donors."""
import argparse
from collections import Counter
import csv
import io
import json
from pathlib import Path
import subprocess
import sys
from zipfile import ZipFile
from search import HERE,ROOT,normal


def run(a):
    bank=json.loads((ROOT/"work/bank9.json").read_bytes())
    archive=[normal(x^y for x,y in zip(r["vertex_sequence"],r["vertex_sequence"][1:])) for r in bank]
    windows={normal(w[j:j+14]) for whole in archive for w in (whole,whole[::-1]) for j in range(len(w)-13)}
    with ZipFile(ROOT/"work/record_snakes.csv.zip") as z:
        rows=list(csv.DictReader(io.StringIO(z.read("snakes_dim9_190.csv").decode())))
    seeds={};source_count=Counter()
    for i,desc in enumerate(rows):
        q=list(map(int,desc["vertices"].split()))
        w=normal(x^y for x,y in zip(q,q[1:]))
        for rev,s in enumerate((w,w[::-1])):
            absent=[int(normal(s[j:j+14]) not in windows) for j in range(len(s)-13)]
            counts=[0]
            for x in absent:counts.append(counts[-1]+x)
            possibilities=[]
            for j in range(len(s)-a.length+1):
                missing=counts[j+a.length-13]-counts[j]
                if missing:possibilities.append((missing,-j))
            # Include a maximal-departure arm and the earliest arm with a
            # missing window. The latter has the longest known continuation.
            for missing,minus_j in dict.fromkeys((max(possibilities),max(possibilities,key=lambda x:x[1])) if possibilities else ()):
                j=-minus_j;guide=normal(s[j:]);seed=guide[:a.length]
                if seed not in seeds or len(guide)>len(seeds[seed][0]):
                    seeds[seed]=(guide,[i,rev,j,missing])
            if possibilities:source_count[i]+=1
    ordered=sorted(seeds,key=lambda s:(-seeds[s][1][-1],s))
    dest=HERE/f"departing-{a.length}.txt"
    dest.write_text("".join(s+" "+seeds[s][0]+"\n" for s in ordered),encoding="ascii")
    info=dict(arm_edges=a.length,eligible_190_donors=len(source_count),roots=len(ordered),
              source_rows=[seeds[s][1] for s in ordered],
              missing_14_windows=dict(Counter(seeds[s][1][-1] for s in ordered)))
    (HERE/f"departing-{a.length}.json").write_text(json.dumps(info,separators=(",",":"))+"\n")
    script=HERE.parent/"300-recutting-188/arms/stitched.py"
    cmd=[sys.executable,"-B",script,str(a.k),"--donors","all","--seed-edges",str(a.length),"--seed-file",dest,
         "--order-seed",str(a.order),"--record","190","--per-root",str(a.nodes),"--nodes",
         str(len(seeds)*a.nodes),"--output",HERE]
    print("seeds",len(seeds),"donors",len(source_count),flush=True)
    subprocess.run(list(map(str,cmd)),check=True)


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("length",type=int);p.add_argument("k",type=int)
    p.add_argument("nodes",type=int);p.add_argument("--order",type=int,default=304)
    run(p.parse_args())
