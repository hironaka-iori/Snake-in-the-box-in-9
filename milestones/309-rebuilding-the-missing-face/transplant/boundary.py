"""Independently inspect every placement at one retained length."""
import argparse
import subprocess
from tempfile import TemporaryDirectory
from pathlib import Path
from math import comb
from scan import HERE,CSC,donors,orbit,vertices,forest,save

def main(a):
    n,bank=donors(a.bank);selected=bank[a.start:a.stop];masks=orbit()
    with TemporaryDirectory() as raw:
        t=Path(raw);data=t/"q";orb=t/"orbit";s=t/"tot";hits=t/"hits";ex=t/"bound.exe"
        data.write_text("".join(",".join(map(str,q))+"\n" for q in selected));orb.write_text("\n".join(map(str,masks)))
        subprocess.run([CSC,"/nologo","/optimize+",f"/out:{ex}",HERE/"Boundary.cs"],check=True)
        subprocess.run(list(map(str,[ex,data,orb,n,a.length,s,hits])),check=True)
        windows,contradictions,local,valid=map(int,s.read_text().split())
        assert windows==sum((len(q)-a.length)*comb(n,5)*(1<<(n-5)) for q in selected)
        cases=[]
        for row in hits.read_text().splitlines():
            i,l,axes,b,m=map(int,row.split());z=set(vertices(m,axes,b));q=selected[i][l:l+a.length+1]
            assert {v for v in q if v&~axes==b}<=z
            u=z|set(q);components=forest(u,n)
            cases.append(dict(source=i+a.start,interval=[l,l+a.length],axes=axes,fixed=b,mask=m,components=len(components),occupancy=len(u)))
        assert len(cases)==valid
        save(HERE/f"boundary-{a.bank}-{a.start}-{a.start+len(selected)}-{a.length}.json",
            dict(bank=a.bank,length=a.length,windows_and_coordinate_faces=windows,contradictory_sites=contradictions,
                surviving_labelled_faces=local,valid_unions=valid,cases=cases))
        print(a.length,windows,contradictions,local,valid,flush=True)
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("bank");p.add_argument("start",type=int);p.add_argument("stop",type=int);p.add_argument("length",type=int);main(p.parse_args())
