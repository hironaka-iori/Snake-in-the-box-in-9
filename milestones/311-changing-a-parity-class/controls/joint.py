"""Obtain simultaneous, whole-path overlaps rather than optimising each parity separately."""
from pathlib import Path
import json
import subprocess
from tempfile import TemporaryDirectory

from overlap import CSC, HERE, M, valid


def main():
    q = json.loads((M / "276-partners-of-optimal-arms/input-arms.json").read_bytes())["published"]["Carlson"]["geometric_vertices"]
    donors = [r for r in json.loads((M / "248-rooted-arm-capacity/parents.json").read_bytes())["rows"] if r["edges"] == 96]
    template = (HERE / "Overlap.cs").read_text(encoding="ascii")
    prefix = template[:template.index("        for(int i=0;i<origins.Length;i++)")]
    main_body = template[template.index("    static void Main("):template.index("        Recurse(0,0,0);")]
    body = (HERE / "Joint.cs").read_text(encoding="ascii")
    source = prefix + body + main_body + """
        Recurse(0,0,0);
        for(int i=0;i<n;i+=2)for(int a=0;a<=49;a++)for(int b=0;b<=48;b++)
            if(census[i/2,a,b]>0)Console.WriteLine(i/2+" "+a+" "+b+" "+census[i/2,a,b]+" "+codes[i/2,a,b]+" "+translations[i/2,a,b]);
    }
}
"""
    rows = [r["path"][k::2] for r in donors for k in (0, 1)]
    grouped = [[] for _ in donors]
    with TemporaryDirectory() as tmp:
        w = Path(tmp)
        cs = w / "Joint.cs"
        cs.write_text(source, encoding="ascii")
        exe = w / "joint.exe"
        subprocess.run([str(CSC), "/nologo", "/optimize+", f"/out:{exe}", str(cs)], check=True)
        jobs = w / "jobs"
        jobs.write_text("".join(",".join(map(str, row))+"\n" for row in [q,*rows]), encoding="ascii")
        for line in subprocess.check_output([str(exe), str(jobs)], text=True).splitlines():
            i, a, b, count, code, shift = map(int, line.split())
            grouped[i].append((a,b,count,code,shift))
    output = []
    for donor, matches in zip(donors, grouped):
        assert sum(n for a,b,n,code,t in matches) == 10321920
        frontier = []
        for a,b,n,code,shift in matches:
            if any(c >= a and d >= b and (a,b) != (c,d) for c,d,*_ in matches):
                continue
            axes = [(code >> (3*(7-j))) & 7 for j in range(8)]
            assert sorted(axes) == list(range(8))
            transformed = [sum((((v ^ shift) >> j) & 1) << k for k,j in enumerate(axes)) for v in q]
            valid(transformed, 8)
            p = donor["path"]
            assert len(set(transformed).intersection(p[::2])) == a and len(set(transformed).intersection(p[1::2])) == b
            frontier.append(dict(shared=[a,b], omissions=[49-a,48-b], isometries=n, permutation=axes,
                                 translation=shift, aligned_98_vertices=transformed))
        best = max(sum(r["shared"]) for r in frontier)
        output.append(dict(donor=donor["donor_index"], maximum_common_sites=best, minimum_omissions=97-best,
                           minimum_sites_outside_donor=99-best, frontier=frontier))
    (HERE / "eight-joint.json").write_text(json.dumps(output, separators=(",",":"))+"\n", encoding="ascii")
    print([(r["donor"],r["maximum_common_sites"],r["minimum_sites_outside_donor"]) for r in output])


if __name__ == "__main__":
    main()
