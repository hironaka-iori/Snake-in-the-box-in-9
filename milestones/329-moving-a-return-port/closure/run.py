"""Run one closure decision under the project's inherited process and memory limits."""
from datetime import datetime,timezone
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/'242-seed-trade-construction'))
from guarded import memory_limit,wait_for_gate

memory_limit(256)
reports=HERE/'runs'
reports.mkdir(exist_ok=True)
grouped=sys.argv[1:2]==['--groups']
script=HERE/('groups.py' if grouped else 'solve.py')
args=sys.argv[2:] if grouped else sys.argv[1:]
digest=sha256(script.read_bytes()).hexdigest()
stamp=datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%S%fZ')
log=reports/(stamp+'.log')
receipt=wait_for_gate([sys.executable,'-B',str(script),*args],HERE,log,900)
receipt.update(arguments=args,script=script.name,script_sha256=digest)
(reports/(stamp+'.json')).write_text(json.dumps(receipt,indent=2)+'\n',encoding='utf-8')
print(log.read_text(encoding='utf-8'),end='')
