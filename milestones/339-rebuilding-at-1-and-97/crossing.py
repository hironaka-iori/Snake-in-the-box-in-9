"""Rebuild all opposite runs for a 34-edge return with a chosen pair of tips."""
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'337-shortening-the-longer-return'))
import rebuild34

if __name__=='__main__':
    rebuild34.HERE=HERE
    if '--ids' not in sys.argv and '--tip' not in sys.argv:
        paths=rebuild34.inputs()[1]
        pair_ids=[str(i) for i,p in enumerate(paths) if (p[0],p[-1]) in ((1,122),(26,97))]
        assert len(pair_ids)==20
        sys.argv.extend(['--ids',*pair_ids])
    rebuild34.main()
