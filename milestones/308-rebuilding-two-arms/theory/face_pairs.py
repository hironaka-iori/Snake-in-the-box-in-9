"""Enumerate adjacent four-dimensional fibres with a fixed separating axis."""
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CSC = Path("C:/Windows/Microsoft.NET/Framework64/v4.0.30319/csc.exe")


def main():
    source = HERE / "FacePairs.cs"
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        exe = work / "pairs.exe"
        census = work / "census.txt"
        subprocess.run([str(CSC), "/nologo", "/optimize+", "/out:" + str(exe), str(source)], check=True)
        subprocess.run([str(exe), str(census)], check=True)
        head, *rows = [list(map(int, line.split())) for line in census.read_text().splitlines()]
    maxima = {}
    by_components = {}
    for v,c,e,count,w in rows:
        maxima[c] = max(maxima.get(c, 0), v)
        by_components[c] = by_components.get(c, 0) + count
    result = dict(cube_dimension=5, separating_coordinate=4, q4_forests=head[0], q4_orbits=head[1],
                  q4_group=head[2], labelled_forests=sum(by_components.values()),
                  max_vertices_by_components=maxima, subsets_by_components=by_components,
                  row_fields=["vertices","components","cross_edges","subsets","example_mask"],
                  compiler_source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(), rows=rows)
    (HERE / "face_pairs.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8",newline="\n")
    print({k:v for k,v in result.items() if k!="rows"})


if __name__ == "__main__":
    main()
