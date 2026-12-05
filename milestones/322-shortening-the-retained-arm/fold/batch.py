"""Run listed finite searches sequentially and retain each completed ledger."""
import sys

from edits import run as edits
from joins import run as joins
from pieces import main as pieces


if __name__=='__main__':
    for job in sys.argv[1:]:
        name,bank,*numbers=job.split(':')
        args=[bank,*map(int,numbers)]
        print('Starting',job,flush=True)
        {'edits':edits,'joins':joins,'pieces':pieces}[name](*args)
