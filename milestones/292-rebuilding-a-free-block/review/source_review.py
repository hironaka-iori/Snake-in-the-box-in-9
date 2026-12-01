"""Account for both manuscripts against the last reviewed source and inspect local citation targets."""
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import re
from urllib.parse import unquote


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
MILESTONES = ROOT / "milestones"
PREVIOUS = next(MILESTONES.glob("282-*")) / "review"
BASE = "086527ea46fc44080037770939666f8c732b648e"
EDITOR = Path("D:/Codex/2026-10-13/new-chat/outputs")
spec = spec_from_file_location("manuscript_coverage", next(MILESTONES.glob("270-*/review/coverage.py")))
coverage = module_from_spec(spec)
spec.loader.exec_module(coverage)
coverage.BASE = BASE


def source_records():
    previous = json.loads((PREVIOUS / "source-coverage.json").read_bytes())
    records = {}
    for name in previous:
        src = ROOT / "paper" / (name + ".tex")
        row = coverage.compare(ROOT, name, None, previous)
        row["authoritative_sha256"] = sha256((EDITOR / src.name).read_bytes()).hexdigest()
        assert row["reviewed_sha256"] == row["authoritative_sha256"]
        text = src.read_text(encoding="utf-8-sig")
        links = re.findall(r"https://github\.com/hironaka-iori/Snake-in-the-box-in-9/(?:tree|blob)/main/([^}#\s]+)", text)
        targets = sorted({unquote(link) for link in links})
        assert all((ROOT / n).exists() for n in targets)
        row["repository_link_targets"] = targets
        row["repository_link_occurrences"] = len(links)
        records[name] = row
    return records


if __name__ == "__main__":
    results = source_records()
    (HERE / "source-coverage.json").write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8", newline="\n")
    for name, result in results.items():
        print(name, result["reviewed_lines"], result["added_or_replaced_lines"], result["repository_link_occurrences"])
