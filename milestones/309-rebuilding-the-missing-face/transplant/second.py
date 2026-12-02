"""Keep two separated donor intervals and all sixteen prescribed face vertices."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from scan import HERE,CSC,donors,vertices,load,save

def main(a):
    n,bank=donors(a.bank);cases=[];unique=set()
    for pattern in a.files:
        for f in sorted(HERE.glob(pattern)):
            for t in load(f)["cases"]:
                k=(t["source"],*t["interval"],t["axes"],t["fixed"],t["mask"])
                if k not in unique:unique.add(k);cases.append(t)
    with TemporaryDirectory() as raw:
        t=Path(raw);data=t/"bank";configs=t/"inputs";out=t/"out";exe=t/"extra.exe"
        data.write_text("".join(",".join(map(str,q))+"\n" for q in bank))
        configs.write_text("".join(",".join(map(str,[r["source"],*r["interval"],r["axes"],r["fixed"]]))+"|"+
            ",".join(map(str,vertices(r["mask"],r["axes"],r["fixed"])))+"\n" for r in cases))
        subprocess.run([CSC,"/nologo","/optimize+",f"/out:{exe}",HERE/"Second.cs"],check=True)
        subprocess.run(list(map(str,[exe,data,configs,n,a.minimum,a.cap,out])),check=True)
        result=[]
        for line in out.read_text().splitlines():
            i,x,y,k,count=map(int,line.split())
            result.append(dict(cases[i],extra=[x,y],components=k,occupancy=count))
        save(HERE/(a.name+".json"),dict(bank=a.bank,base_configurations=len(cases),minimum_second_edges=a.minimum,
            retained_per_component_count=a.cap,cases=result))
        print(len(cases),len(result),max((r["occupancy"] for r in result),default=None),flush=True)
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("bank");p.add_argument("name");p.add_argument("files",nargs="+")
    p.add_argument("--minimum",type=int,default=8);p.add_argument("--cap",type=int,default=4)
    main(p.parse_args())
