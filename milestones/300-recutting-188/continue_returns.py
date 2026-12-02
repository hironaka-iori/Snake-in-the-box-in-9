"""Complete successive 189-or-longer returns with one 188-edge intermediate per ancestry branch."""
import argparse
import gc
from types import SimpleNamespace
from descend import HERE,main as enumerate_level,old


def run(last):
    for level in range(3,last+1):
        prior=old.read(HERE/f"level-{level-1}-summary.json")
        if not prior["complete"] or prior["new_facets"]==0:break
        file=HERE/f"level-{level}-summary.json"
        if not file.exists():
            enumerate_level(SimpleNamespace(level=level,target=None,start=0,stop=None))
            gc.collect()
        result=old.read(file)
        if not result["complete"] or result["new_facets"]==0:break


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--last",type=int,default=15)
    run(p.parse_args().last)
