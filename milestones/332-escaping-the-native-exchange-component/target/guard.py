"""Run this campaign under the project's single-worker resource guard."""
from datetime import datetime,timezone
from pathlib import Path
import json
import sys
import time

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/'242-seed-trade-construction'))
from guarded import memory_limit,run,snapshot

memory_limit(256)
reports=HERE/'runs'
reports.mkdir(exist_ok=True)
stamp=datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%S%fZ')
log=reports/(stamp+'.log')
try:
    args=sys.argv[1:]
    if args[:1]==['--recheck']:
        script=HERE/'recheck.py'
        args=args[1:]
    else:
        script=HERE/'campaign.py'
    stop=args[args.index('--until')+1] if '--until' in args else '23:59:59'
    state=None
    hard=args[args.index('--stop')+1] if '--stop' in args else None
    if hard:
        del args[args.index('--stop'):args.index('--stop')+2]
    while datetime.now(timezone.utc).strftime('%H:%M:%S')<stop:
        state=snapshot()
        if not state['errors'] and not state['processes'] and state['free_bytes']>=1024**3:
            deadline=600
            if hard:
                now=datetime.now(timezone.utc)
                end=datetime.combine(now.date(),datetime.strptime(hard,'%H:%M:%S').time(),tzinfo=timezone.utc)
                deadline=max(.05,(end-now).total_seconds()-.5)
            try:
                receipt=run([sys.executable,'-B',str(script),*args],HERE,log,deadline)
                break
            except RuntimeError as error:
                detail=error.args[0]
                if not isinstance(detail,tuple) or detail[0]!='Startup resource gate':
                    raise
        time.sleep(.5)
    else:
        receipt={'status':'startup deadline','last_snapshot':state}
except Exception as error:
    receipt={'error':repr(error)}
receipt.update(arguments=sys.argv[1:])
(reports/(stamp+'.json')).write_text(json.dumps(receipt,indent=2)+'\n',encoding='utf-8')
print(receipt)
if log.exists():
    print(log.read_text(encoding='utf-8'))
