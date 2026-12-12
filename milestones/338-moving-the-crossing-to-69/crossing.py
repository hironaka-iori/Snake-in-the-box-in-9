"""Use the full free-facet calculation with the longer return now crossing at 69."""
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'337-shortening-the-longer-return'))
import rebuild34

if __name__=='__main__':
    rebuild34.HERE=HERE
    if '--ids' not in sys.argv and '--tip' not in sys.argv:
        sys.argv.extend(['--tip','69'])
    rebuild34.main()
