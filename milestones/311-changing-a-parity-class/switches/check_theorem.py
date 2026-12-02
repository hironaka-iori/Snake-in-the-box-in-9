"""Elaborate the two-donor switching theorem with the project resource guard."""
import argparse
from datetime import datetime,timezone
from hashlib import sha256
import json
from pathlib import Path
from shutil import which
import sys

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parents[1]/'242-seed-trade-construction'))
from guarded import wait_for_gate,memory_limit

parser=argparse.ArgumentParser()
parser.add_argument('--lean')
args=parser.parse_args()
lean=args.lean or which('lean') or 'D:/Codex/2026-10-01/it-should-have-a-property-of/work/lean-research/lean-4.19.0-windows/bin/lean.exe'
source=here/'CoverReachability.lean'
hard_limit=memory_limit(256)
runs=here/'runs';runs.mkdir(exist_ok=True)
stem='lean-'+datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%S%fZ')
version_log=runs/(stem+'-version.log');proof_log=runs/(stem+'.log')
wait_for_gate([lean,'--version'],here,version_log,60)
receipt=wait_for_gate([lean,'-j','1','-s','8192',source.name],here,proof_log,60)
text=proof_log.read_text(encoding='utf-8')
print(text)
if 'sorryAx' in text or 'warning:' in text or 'error:' in text:raise ValueError(text)
receipt.update(file=source.name,sha256=sha256(source.read_bytes()).hexdigest(),lean=version_log.read_text().strip(),log=proof_log.name)
(here/'lean-check.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(receipt['lean'])
