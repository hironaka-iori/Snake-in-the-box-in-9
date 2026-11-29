"""Keep the frequent middle's 93-edge prefix; both free ends may use the full cube."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(next(HERE.parent.glob("283-*"))))
from search import decide, parent, read

if __name__ == "__main__":
    file=HERE/"decisions.json"
    data=read(file) if file.exists() else {}
    decide(HERE,data,"unrestricted",parent()[:94],192,45)
