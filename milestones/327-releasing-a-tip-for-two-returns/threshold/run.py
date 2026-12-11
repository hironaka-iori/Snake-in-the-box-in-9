"""Run one joint threshold decision inside the project's resource limits."""
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/'242-seed-trade-construction'))
from guarded import memory_limit, wait_for_gate

memory_limit(256)
folder = HERE/'runs'
folder.mkdir(exist_ok=True)
stamp = datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%S%fZ')
batch = sys.argv[1:2] == ['--batch']
script = HERE/('batch.py' if batch else 'joint.py')
arguments = sys.argv[2:] if batch else sys.argv[1:]
script_hash = sha256(script.read_bytes()).hexdigest()
log = folder/(stamp+'.log')
result = wait_for_gate([sys.executable,'-B',str(script),*arguments],HERE,log,900)
result.update(arguments=arguments,script=script.name,source_sha256=script_hash)
(folder/(stamp+'.json')).write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(log.read_text(encoding='utf-8'),end='')
