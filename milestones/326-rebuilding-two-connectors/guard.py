"""Run one research calculation or typesetter under the established project limits."""
from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / '242-seed-trade-construction'))
from guarded import compile_receipt, compile_one, memory_limit, wait_for_gate

name, *args = sys.argv[1:]
if name == '--folder':
    folder, name, *args = args
    HERE = Path(folder).resolve()
reports = HERE / 'runs'
reports.mkdir(exist_ok=True)
stamp = datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%S%fZ')
base = reports / (name + '-' + stamp)
if name in ('snake9_research', 'snake9_frontier_explanation'):
    compile_receipt.run = wait_for_gate
    result = compile_one(name)
else:
    memory_limit(256)
    source = HERE / (name + '.py')
    log = base.with_suffix('.log')
    result = wait_for_gate([sys.executable, '-B', str(source), *args], HERE, log, 900)
    result.update(script=source.name, arguments=args, source_sha256=sha256(source.read_bytes()).hexdigest())
    print(log.read_text(encoding='utf8'), end='')
base.with_suffix('.json').write_text(json.dumps(result, indent=2)+'\n', encoding='utf8', newline='\n')
