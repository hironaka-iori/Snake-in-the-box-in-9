"""Close the remaining gap between forest compatibility and an actual connecting snake."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
from batch import HERE,PREV
import boundary,join,frontier

def main():
    dest=HERE/"overlap";dest.mkdir(exist_ok=True)
    with TemporaryDirectory() as raw:
        w=Path(raw)/"calculations";w.mkdir()
        for name in ("Boundary.cs","Join.cs","all-143.json","boundary-records-0-131-155.json"):
            shutil.copyfile(PREV/name,w/name)
        boundary.HERE=join.HERE=frontier.HERE=w
        frontier.main()
        for f in w.glob("*.json"):
            if f.name not in ("all-143.json","boundary-records-0-131-155.json"):shutil.copyfile(f,dest/f.name)
        if (w.parent/"longer-snake.json").exists():shutil.copyfile(w.parent/"longer-snake.json",HERE.parent/"longer-snake.json")
if __name__=="__main__":main()
