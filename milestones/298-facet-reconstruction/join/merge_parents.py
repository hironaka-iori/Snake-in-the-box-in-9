"""Combine completed ranges from the 190-edge parent enumeration."""
from pathlib import Path
import argparse,json
from repair import word
from run import valid

HERE=Path(__file__).resolve().parent


def main(limit):
    prefix=f"extended-190-harvest{limit}"
    files=sorted(HERE.glob(prefix+"-*-*.json"))
    assert files
    covered=set();witnesses={};ranges=[]
    for file in files:
        data=json.loads(file.read_bytes());lo,hi=data["first"],data["last_exclusive"]
        assert not covered.intersection(range(lo,hi))
        if data["complete"]:covered.update(range(lo,hi))
        ranges.append([lo,hi,data["complete"]])
        for row in data.get("distinct_snakes",[]):
            q=row["path"];valid(q,9);assert len(q)>=191
            witnesses[min(word(q),word(q[::-1]))]=row
    record=dict(group="extended",target=190,ranges=ranges,complete=len(covered)==8278,
                fully_covered_indices=len(covered),distinct_snakes=list(witnesses.values()))
    (HERE/(prefix+".json")).write_text(json.dumps(record,separators=(",",":"))+"\n",encoding="utf8")
    print(len(files),len(covered),len(witnesses),flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--limit",type=int,default=64);main(p.parse_args().limit)
