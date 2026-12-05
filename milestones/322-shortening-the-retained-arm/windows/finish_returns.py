"""Finish the guarded 192-edge pass and record its geometric and constructive evidence."""
from datetime import datetime,timezone
from pathlib import Path
from runpy import run_path
import sys

HERE=Path(__file__).resolve().parent


def run(script,*args):
    sys.argv=[script,*args]
    run_path(str(HERE/(script+'.py')),run_name='__main__')


def main():
    cutoff=datetime.fromisoformat(sys.argv[1])
    def left():
        return (cutoff-datetime.now(timezone.utc)).total_seconds()
    run('return_summary')
    if left()>25:
        run('return_census','--seconds','5','--bridges','--until',cutoff.isoformat())
        run('return_summary')
    if left()>30:
        from windows import read
        coverage=read(HERE/'return-coverage.json')
        if coverage['solver_parity_cases_closed']<30:
            run('return_census','--seconds','12','--bridges','--until',cutoff.isoformat())
            run('return_summary')
    if left()>20:
        run('return_grafts','--seconds',str(min(20,int(left()-12))))
    if left()>18:
        run('return-threshold')
        run('frontier','93','92')
    if left()>25:
        run('return_search','191','190','188','186','--bridges','--seconds','6','--limit',
            str(max(1,int((left()-12)/10))))


if __name__=='__main__':
    main()
