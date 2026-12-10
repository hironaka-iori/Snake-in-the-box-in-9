#!/bin/bash
# Run shard W of NW of the non-bank half-fixed 192 sweep on 4 cores (resumable).
# usage (from repo root): milestones/42-new-methods/D/sweep_shard.sh W NW [TL=600] [SET=v1|ext]
# deps: python3, python-sat (pip install python-sat), cadical binary on PATH.
cd "$(dirname "$0")"
python3 -c "import pysat" 2>/dev/null || pip install -q python-sat
command -v cadical >/dev/null || { echo "cadical not on PATH"; exit 1; }
exec python3 nonbank_sweep.py "$1" "$2" 4 "${3:-600}" "${4:-v1}"
