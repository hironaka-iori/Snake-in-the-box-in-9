"""Redraw either chronological parity on every one-coordinate interval lift."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
import sys

HERE = Path(__file__).resolve().parent
OLD = HERE.parents[1] / "312-lifting-a-donor-interval"
sys.path.insert(0, str(OLD / "theory"))
from copies import CSC, inputs, check

def main(bank, start, end):
    n, donors = inputs(bank)
    chosen = donors[start:end]
    with TemporaryDirectory() as temp:
        work = Path(temp)
        source, paths, stats = [work / s for s in ("sources","paths","stats")]
        exe = work / "parity.exe"
        subprocess.run([CSC, "/nologo", "/optimize+", f"/out:{exe}", HERE / "ParityLift.cs"], check=True)
        source.write_text("\n".join(",".join(map(str, q)) for q in chosen))
        subprocess.run([exe,str(n),source,paths,stats,str(int(n==9))],check=True)
        wins = []
        for line in paths.read_text().splitlines():
            i, mask, left, right, phase, vertices = line.split()
            i, mask, left, right, phase = map(int, (i, mask, left, right, phase))
            q = chosen[i]
            p = list(map(int, vertices.split(",")))
            lifted = q[:left+1]+[v^mask for v in q[left:right+1]]+q[right:]
            assert p[phase::2] == lifted[phase::2] and len(p)==len(q)+2
            wins.append(dict(donor=start+i,interval=[left,right],mask=mask,phase=phase,vertices=p,
                             verified_pairs=check(p,n)))
        rows=[list(map(int,line.split())) for line in stats.read_text().splitlines()]
        if not wins or n!=9:
            assert len(rows)==len(chosen)
            for i,charts,success in rows:
                v=len(chosen[i])
                assert charts==n*v*(v+1)
        report=dict(bank=bank,start=start,end=start+len(chosen),rows=rows,witnesses=wins,
                    charts=sum(r[1] for r in rows),successful=sum(r[2] for r in rows))
        (HERE/f"{bank}-{start}-{end}.json").write_text(json.dumps(report,separators=(",",":"))+"\n")
        print(bank,start,end,report["charts"],report["successful"],len(wins))

if __name__=="__main__":
    main(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
