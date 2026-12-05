"""Audit the stored compressed certificate pairs against the replay receipts."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import gzip
import hashlib
import json
import sys
import time

summary = json.loads(Path('snapshot-summary.json').read_text())
deadline = float(sys.argv[1])
cases = [x for x in summary['rows'] if x['status'] == 'certificate_checked']

def audit(row):
    if time.time() >= deadline - 2:
        return {'label':row['label'],'status':'not_audited_before_deadline'}
    d = Path('runs') / row['label']
    try:
        assert 's VERIFIED' in (d/'drat-trim.log').read_text()
        for name, wanted in row['sha256'].items():
            with gzip.open(d/(name+'.gz'),'rb') as f:
                assert hashlib.file_digest(f,'sha256').hexdigest() == wanted, name
        return {'label':row['label'],'status':'hashes_match_and_replay_logged'}
    except (OSError, AssertionError) as e:
        return {'label':row['label'],'status':'audit_error','detail':str(e)}

with ThreadPoolExecutor(max_workers=5) as pool:
    for result in pool.map(audit,cases):
        print(json.dumps(result),flush=True)
