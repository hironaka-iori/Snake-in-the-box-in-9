"""Run reproducible sliding-window families without storing duplicate seed paths per job."""
import argparse
import importlib.util
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from blocks import HERE, donors, cases

spec=importlib.util.spec_from_file_location("block_native_search",HERE/"native/search.py")
native=importlib.util.module_from_spec(spec);spec.loader.exec_module(native)


def jobs(group, trim, width, stride, cap, target):
    for name,(dim,path) in donors().items():
        if group=="191" and not name.startswith("191-"):
            continue
        if group=="190" and not name.startswith("190-"):
            continue
        if group=="q8" and not (name.startswith("q8-") or name=="changed-8"):
            continue
        if group not in ("191","190","q8") and name!=group:
            continue
        for row in cases(name,dim,path,trim,width,stride):
            yield dict(row,cap=cap,target=target)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("group")
    for key in ("trim","width","stride","cap","target"):
        ap.add_argument(key,type=int)
    args=ap.parse_args()
    out=HERE/"surveys"/f"{args.group}-t{args.trim}-w{args.width}-s{args.stride}-n{args.cap}-l{args.target}.jsonl"
    with TemporaryDirectory() as tmp:
        file=Path(tmp)/"cases.jsonl"
        with file.open("w",encoding="ascii") as stream:
            for job in jobs(**vars(args)):
                stream.write(json.dumps(job,separators=(",",":"))+"\n")
        native.run(file,out)
