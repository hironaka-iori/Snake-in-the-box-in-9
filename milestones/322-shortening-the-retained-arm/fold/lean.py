"""Compile the pairwise fold criterion, one Lean thread and 60 seconds."""
from hashlib import sha256
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

here=Path(__file__).resolve().parent
previous=here.parents[1]/'240-five-count-recovery/data/EightCubeObstruction240-execution.json'
lean=Path(json.loads(previous.read_bytes())['lean_bin'])/'lean.exe'
source=here/'Fold.lean'
sys.path.insert(0,str(here.parents[1]/'242-seed-trade-construction'))
from guarded import memory_limit, wait_for_gate

memory_limit(256)
with TemporaryDirectory() as tmp:
    command=[str(lean),'-j','1','-s','8192','-o',str(Path(tmp)/'Fold.olean'),source.name]
    log=here/'runs/fold-lean.log'
    receipt=wait_for_gate(command,here,log,60)
    obj=Path(tmp)/'Fold.olean'
    record=dict(source=source.name,source_sha256=sha256(source.read_bytes()).hexdigest(),
                compiler=str(lean),threads=1,deadline_seconds=60,object_sha256=sha256(obj.read_bytes()).hexdigest(),
                guard=receipt,compiler_output=log.read_text())
    (here/'lean.json').write_text(json.dumps(record,indent=2)+'\n')
