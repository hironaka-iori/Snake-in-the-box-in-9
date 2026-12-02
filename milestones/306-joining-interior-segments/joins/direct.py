"""Run the archived direct join in this round's separate output folder."""
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
PRIOR=HERE.parents[1]/"305-rebuilding-the-middle"/"bridges"
sys.path.insert(0,str(PRIOR))
from tight import once
import whole

source=(PRIOR/"whole.py").read_text(encoding="utf8")
source=once(source,'out=HERE/f"whole-','out=OUTPUT/f"whole-')
source=once(source,'save(HERE/f"whole-','save(OUTPUT/f"whole-')
source=once(source,'save(HERE.parent/"longer-snake.json"','save(OUTPUT.parent/"longer-snake.json"')
exec(compile(source, str(PRIOR/"whole.py"), "exec"),dict(OUTPUT=HERE,__name__="__main__"))
