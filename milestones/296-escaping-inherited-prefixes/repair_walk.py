"""Repair fixed-length cube walks using neutral and uphill changes to arm transitions."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from witness_audit import HERE, check_path
from escape import bridges
from bridge import parent

CSC=Path("C:/Windows/Microsoft.NET/Framework64/v4.0.30319/csc.exe")


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--jobs",default="305:190,305:191,48:191,48:192")
    parser.add_argument("--seconds",type=int,default=20)
    parser.add_argument("--iterations",type=int,default=50000)
    parser.add_argument("--samples",type=int,default=180)
    parser.add_argument("--seed",type=int,default=296)
    parser.add_argument("--output",default="repair-walk.json")
    args=parser.parse_args()
    donor,lo,hi=parent()
    assert len(donor)==191 and donor[95]==48
    check_path(donor)
    middles=bridges()
    if donor[lo:hi+1] != middles[48]:
        lo,hi=len(donor)-hi-1,len(donor)-lo-1
        donor=donor[::-1]
    assert donor[lo:hi+1]==middles[48]
    source=HERE/"repair_walk.cs"
    output=dict(settings=vars(args),source_sha256=sha256(source.read_bytes()).hexdigest(),jobs=[])
    with TemporaryDirectory(prefix="snake296-defect-") as tmp:
        temp=Path(tmp)
        exe=temp/"repair.exe"
        subprocess.run([str(CSC),"/nologo","/optimize+","/out:"+str(exe),str(source)],check=True)
        for item in args.jobs.split(","):
            bridge,target=map(int,item.split(":"))
            if target<190 or target>253:
                raise ValueError("Target must be between 190 and 253 edges")
            p=donor[:lo]+middles[bridge]+donor[hi+1:]
            defects=[(i,j) for j in range(len(p)) for i in range(j-1) if (p[i]^p[j]).bit_count()<2]
            assert len(defects)==(bridge==305) and all((a^b).bit_count()==1 for a,b in zip(p,p[1:]))
            seed=args.seed+bridge*1000+target
            path_file=temp/"input.txt"
            path_file.write_text(" ".join(map(str,p)),encoding="ascii")
            report=temp/"result.txt"
            cmd=[exe,path_file,report,lo,hi,target,args.seconds,args.iterations,seed,args.samples]
            subprocess.run(list(map(str,cmd)),check=True)
            lines=report.read_text(encoding="utf8").splitlines()
            start,best,iterations,proposals,millis=map(int,lines[0].split())
            count,minimum,neutral=map(int,lines[1].split())
            row=dict(bridge=bridge,target=target,seed=seed,
                     donor_defect_pairs=defects,initial_defects=start,minimum_defects=best,
                     iterations=iterations,proposals=proposals,elapsed_ms=millis,
                     initial_neighbourhood=dict(moves=count,minimum_defects=minimum,equal_score=neutral))
            if best==0:
                q=list(map(int,lines[2].split()))
                check_path(q)
                index=q.index(middles[bridge][0])
                assert len(q)==target+1 and q[index:index+len(middles[bridge])]==middles[bridge]
                row.update(status="witness",path=q,edges=target,arm_lengths=[index,len(q)-index-len(middles[bridge])])
            else:
                assert len(lines)==2
                row["status"]="near-miss"
            output["jobs"].append(row)
            path=HERE/args.output
            temporary=path.with_suffix(".tmp")
            temporary.write_text(json.dumps(output,separators=(",",":"))+"\n",encoding="utf8")
            temporary.replace(path)
            print(bridge,target,start,best,iterations,proposals,flush=True)
            if best==0 and target>=192:
                break


if __name__=="__main__":
    main()
