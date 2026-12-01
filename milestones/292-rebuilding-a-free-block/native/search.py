"""Search one or two retained intervals using a native connector and two free tails."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(next(HERE.parent.parent.glob("279-*"))))
from prefix import check, compile_worker


def digest(data):
    return sha256(data).hexdigest()


def records(path):
    with path.open(encoding="utf-8-sig") as stream:
        if path.suffix.lower() == ".jsonl":
            for line in stream:
                if line.strip():
                    yield json.loads(line)
        else:
            yield from json.load(stream)


def normalise(job):
    path, dim = job["path"], job["dimension"]
    if dim not in (8, 9) or not path or max(path) >= 1 << dim:
        raise ValueError("Expected an eight- or nine-dimensional seed")
    blocks = sorted(job["blocks"])
    if len(blocks) > 2 or any(not 0 <= a <= b < len(path) for a,b in blocks):
        raise ValueError("Expected up to two inclusive index intervals")
    if len(blocks) == 2 and blocks[1][0] <= blocks[0][1]+1:
        blocks = [[blocks[0][0], max(blocks[0][1],blocks[1][1])]]
    if not 0 <= job["target"] <= 1 << dim or not 1 <= job["cap"] < 1 << 63:
        raise ValueError("Expected a nonnegative target and positive node limit")
    return blocks


def run(source, destination):
    worker = HERE/"BlockSearch.cs"
    worker_hash = digest(worker.read_bytes())
    driver_hash = digest(Path(__file__).read_bytes())
    done = {}
    if destination.exists():
        for old in records(destination):
            if old["worker_sha256"] == worker_hash and old["driver_sha256"] == driver_hash:
                done[old["id"]] = old["job_sha256"]
    seen, paths = set(), set()
    destination.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory() as folder:
        scratch = Path(folder)
        tsv, manifest = scratch/"native.tsv", scratch/"pending.jsonl"
        with tsv.open("w",encoding="ascii") as args, manifest.open("w",encoding="ascii") as meta:
            for job in records(source):
                key = str(job["id"])
                if key in seen:
                    raise ValueError("Duplicate case identifier " + key)
                seen.add(key)
                blocks = normalise(job)
                path = job["path"]
                seed_hash = digest(json.dumps(path,separators=(",",":")).encode())
                if seed_hash not in paths:
                    check(path)
                    paths.add(seed_hash)
                row = dict(id=key,dimension=job["dimension"],target=job["target"],cap=job["cap"],
                           blocks=blocks,seed_sha256=seed_hash,worker_sha256=worker_hash,driver_sha256=driver_hash)
                row["job_sha256"] = digest(json.dumps(row,sort_keys=True,separators=(",",":")).encode())
                if done.get(key) == row["job_sha256"]:
                    continue
                required = [path[a:b+1] for a,b in blocks]
                args.write("\t".join([str(len(seen)),str(row["dimension"]),str(row["target"]),str(row["cap"]),
                                    ";".join(",".join(map(str,r)) for r in required) or "-"])+"\n")
                meta.write(json.dumps([len(seen),row,required],separators=(",",":"))+"\n")
        if manifest.stat().st_size == 0:
            return
        exe = compile_worker(worker,scratch)
        count = 0
        outcomes = {}
        with subprocess.Popen([str(exe),str(tsv)],stdout=subprocess.PIPE,text=True) as process:
            try:
                with destination.open("a",encoding="utf-8",newline="\n") as out:
                    for line, entry in zip(process.stdout,records(manifest), strict=True):
                        serial, status, nodes, bridges, bounds, witness = line.rstrip("\r\n").split("\t")
                        n, row, required = entry
                        assert int(serial)==n and status in ("excluded","open","witness")
                        row.update(status=status,nodes=int(nodes),bridges=int(bridges),bounds=int(bounds))
                        assert row["nodes"]<=row["cap"]
                        if status=="open":
                            assert row["nodes"]==row["cap"]
                        elif status=="witness":
                            p = list(map(int,witness.split(",")))
                            check(p)
                            assert len(p)-1>=row["target"] and max(p)<1<<row["dimension"]
                            assert set(v for block in required for v in block)<=set(p)
                            row.update(length=len(p)-1,path=p)
                        out.write(json.dumps(row,separators=(",",":"))+"\n")
                        out.flush()
                        count += 1
                        outcomes[status] = outcomes.get(status,0)+1
                        if status=="witness" and row["dimension"]==9 and row["length"]>=192:
                            print(row["id"],"verified",row["length"],flush=True)
                            process.kill()
                            return
                if process.wait():
                    raise RuntimeError("Native enumeration failed")
            finally:
                if process.poll() is None:
                    process.kill()
        print(count,outcomes,flush=True)


if __name__=="__main__":
    run(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve())
