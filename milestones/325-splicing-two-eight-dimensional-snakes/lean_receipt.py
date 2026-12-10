"""Check the horizontal parity recurrence with the project's one-thread Lean."""
from hashlib import sha256
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'242-seed-trade-construction'))
from guarded import memory_limit, wait_for_gate
memory_limit(256)
config = here.parent/'240-five-count-recovery/data/EightCubeObstruction240-execution.json'
lean = Path(json.loads(config.read_bytes())['lean_bin'])/'lean.exe'
source = here/'PortParity.lean'
with TemporaryDirectory() as work:
    obj = Path(work)/'PortParity.olean'
    log = here/'runs/port-parity-lean.log'
    log.parent.mkdir(exist_ok=True)
    guarded = wait_for_gate([str(lean), '-j', '1', '-s', '8192', '-o', str(obj), source.name],
                            here,log,60)
    output = log.read_text(encoding='utf-8')
    print(output.encode('ascii','backslashreplace').decode(), end='')
    if 'sorryAx' in output or 'warning:' in output or output.count('axioms') != 4:
        raise RuntimeError('Lean did not verify all four declarations')
    proof = dict(source=source.name,sha256=sha256(source.read_bytes()).hexdigest(),
                 compiler=str(lean),object_sha256=sha256(obj.read_bytes()).hexdigest(),
                 arguments=['-j','1','-s','8192'],limit_seconds=60,
                 declarations=output.splitlines(),resource_receipt=guarded)
    (here/'lean.json').write_text(json.dumps(proof,indent=2)+'\n',encoding='utf-8',newline='\n')
