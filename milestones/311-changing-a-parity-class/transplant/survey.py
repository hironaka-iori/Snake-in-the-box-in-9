"""Survey a bounded tranche of the complete near-record donor catalogue."""
from argparse import ArgumentParser
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/"310-recombining-missing-face-snakes/transplant"))
import batch
if __name__=="__main__":
    p=ArgumentParser();p.add_argument("bank");p.add_argument("start",type=int);p.add_argument("stop",type=int);p.add_argument("minimum",type=int)
    p.add_argument("--samples",type=int,default=8);p.add_argument("--cap",type=int,default=220000)
    p.add_argument("--take",type=int,default=0);p.add_argument("--harvest",type=int,default=187);p.add_argument("--second",action="store_true")
    batch.HERE=HERE;batch.main(p.parse_args())
