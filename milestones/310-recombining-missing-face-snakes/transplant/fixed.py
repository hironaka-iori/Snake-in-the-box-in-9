"""Connect every surviving face placement at a fixed near-record overlap length."""
from argparse import ArgumentParser,Namespace
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
from batch import HERE,PREV
import boundary,join

def main(a):
    label=f"boundary-{a.bank}-{a.start}-{a.stop}-{a.length}"
    out=f"fixed-{a.bank}-{a.start}-{a.stop}-{a.length}-{a.cap}"
    with TemporaryDirectory() as raw:
        w=Path(raw)/"calculation";w.mkdir()
        for name in ("Join.cs","Boundary.cs"):shutil.copyfile(PREV/name,w/name)
        boundary.HERE=join.HERE=w
        if (HERE/(label+".json")).exists():shutil.copyfile(HERE/(label+".json"),w/(label+".json"))
        else:
            boundary.main(a)
            shutil.copyfile(w/(label+".json"),HERE/(label+".json"))
        join.main(Namespace(bank=a.bank,name=out,inputs=[label+".json"],take=0,cap=a.cap,harvest=a.harvest))
        shutil.copyfile(w/(out+".json"),HERE/(out+".json"))
        if (w.parent/"longer-snake.json").exists():shutil.copyfile(w.parent/"longer-snake.json",HERE.parent/"longer-snake.json")
if __name__=="__main__":
    p=ArgumentParser();p.add_argument("bank");p.add_argument("start",type=int);p.add_argument("stop",type=int);p.add_argument("length",type=int)
    p.add_argument("--cap",type=int,default=200000);p.add_argument("--harvest",type=int,default=187)
    main(p.parse_args())
