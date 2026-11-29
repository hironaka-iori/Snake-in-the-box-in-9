"""Shorten the retained interval without fixing its position in the completed snake."""
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(next(HERE.parent.glob("283-*"))))
from search import decide, parent, read
if __name__=="__main__":
    ledger=read(HERE/"decisions.json")
    for trim in map(int,sys.argv[1:]):
        m=parent()[trim:-trim]
        tag=f"central-{len(m)-1}"
        decide(HERE,ledger,tag,m,192,32)
        if any(v["status"]!="excluded" for v in ledger[tag]["cases"].values()): break
