"""Compare both manuscripts with the last reviewed copies and resolve their evidence links."""
from argparse import ArgumentParser
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import re
from urllib.parse import unquote

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
EDITOR = Path("D:/Codex/2026-10-13/new-chat/outputs")
MILESTONES = ROOT / "milestones"
BASELINE = "bf762cadf78894f32a69ba941f4ab9d0fb20b172"
PREVIOUS = MILESTONES / "292-rebuilding-a-free-block/review/source-coverage.json"
spec = spec_from_file_location("coverage", next(MILESTONES.glob("270-*/review/coverage.py")))
coverage = module_from_spec(spec)
spec.loader.exec_module(coverage)
coverage.BASE = BASELINE


def read_sources():
    previous = json.loads(PREVIOUS.read_bytes())
    output = {}
    for name in previous:
        source = ROOT / "paper" / (name + ".tex")
        row = coverage.compare(ROOT, name, None, previous)
        row["authoritative_sha256"] = sha256((EDITOR / source.name).read_bytes()).hexdigest()
        assert row["authoritative_sha256"] == row["reviewed_sha256"]
        links = re.findall(r"https://github\.com/hironaka-iori/Snake-in-the-box-in-9/(?:tree|blob)/main/([^}#\s]+)",
                           source.read_text(encoding="utf-8-sig"))
        targets = sorted({unquote(link) for link in links})
        assert all((ROOT / target).exists() for target in targets)
        row.update(repository_link_occurrences=len(links), repository_link_targets=targets)
        output[name] = row
    return output


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--output", type=Path, default=HERE / "source-coverage.json")
    destination = parser.parse_args().output
    records = read_sources()
    destination.write_text(json.dumps(records, indent=2) + "\n", encoding="utf8", newline="\n")
    for name, row in records.items():
        print(name, row["unchanged_lines"], row["added_or_replaced_lines"], row["reviewed_lines"])
