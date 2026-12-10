"""Run the calibration, local repair, and witness-guided search sequentially."""
from argparse import Namespace
from construct import main as rebuild
from partner_retention import main as retention
from sat_repair import search


def beam(offset,edges,seconds,width,routes,repairs,seeds=100,seed=323,resume=False):
    rebuild(Namespace(donor=59,offset=offset,edges=edges,width=width,seconds=seconds,seed=seed,
                      routes=routes,repairs=repairs,seeds=seeds,resume=resume))


if __name__=='__main__':
    beam(5,91,6,64,4,20,seeds=30)
    retention()
    beam(0,92,4,64,3,30)
    beam(0,91,12,100,4,28)
    search('construction-59-0-91-323.json',20,2,323)
    beam(0,92,9,80,3,20,seed=324,resume=True)
