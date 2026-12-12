"""Apply the child-process and memory limits of Round 334 to this milestone."""
from pathlib import Path
import runpy
import sys

here=Path(__file__).resolve().parent
sys.argv[1]=str(here/sys.argv[1])
runpy.run_path(str(here.parent/'334-rebuilding-all-long-returns/bounded.py'),run_name='__main__')
