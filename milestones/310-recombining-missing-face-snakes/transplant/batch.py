"""Apply the Round 309 geometry and assembly to fresh donor batches."""
from argparse import Namespace,ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil,sys

HERE=Path(__file__).resolve().parent
PREV=HERE.parents[1]/"309-rebuilding-the-missing-face/transplant"
sys.path.insert(0,str(PREV))
import scan,join,second

def main(a):
    with TemporaryDirectory() as raw:
        w=Path(raw)/"calculation";w.mkdir()
        for name in ("Scan.cs","Join.cs","Second.cs"):shutil.copyfile(PREV/name,w/name)
        scan.HERE=join.HERE=second.HERE=w
        prefix=f"{a.bank}-{a.start}-{a.stop}-{a.minimum}"
        if (HERE/(prefix+".json")).exists():
            shutil.copyfile(HERE/(prefix+".json"),w/(prefix+".json"))
        else:
            scan.main(Namespace(bank=a.bank,start=a.start,stop=a.stop,minimum=a.minimum,cap=a.samples))
            shutil.copyfile(w/(prefix+".json"),HERE/(prefix+".json"))
        if a.second:
            second.main(Namespace(bank=a.bank,name=prefix+"-two",files=[prefix+".json"],minimum=8,cap=3))
            prefix+="-two";shutil.copyfile(w/(prefix+".json"),HERE/(prefix+".json"))
        out=prefix+f"-grow-{a.cap}"
        join.main(Namespace(bank=a.bank,name=out,inputs=[prefix+".json"],take=a.take,cap=a.cap,harvest=a.harvest))
        shutil.copyfile(w/(out+".json"),HERE/(out+".json"))
        if (w.parent/"longer-snake.json").exists():shutil.copyfile(w.parent/"longer-snake.json",HERE.parent/"longer-snake.json")

if __name__=="__main__":
    p=ArgumentParser();p.add_argument("bank");p.add_argument("start",type=int);p.add_argument("stop",type=int);p.add_argument("minimum",type=int)
    p.add_argument("--samples",type=int,default=8);p.add_argument("--cap",type=int,default=180000)
    p.add_argument("--take",type=int,default=0);p.add_argument("--harvest",type=int,default=187);p.add_argument("--second",action="store_true")
    main(p.parse_args())
