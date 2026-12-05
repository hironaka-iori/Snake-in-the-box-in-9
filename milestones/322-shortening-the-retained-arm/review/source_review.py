"""Compare the two current manuscripts with the published Round 312 review."""
from argparse import ArgumentParser
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
MILESTONES = HERE.parents[1]
spec = spec_from_file_location(
    "manuscript_review", MILESTONES / "302-local-arm-words/review/source_review.py"
)
review = module_from_spec(spec)
spec.loader.exec_module(review)
review.coverage.BASE = "6fdf86e612499e439af5150842ab499bc1d4f553"
review.PREVIOUS = MILESTONES / "312-lifting-a-donor-interval/review/source-coverage.json"


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=HERE / "source-coverage.json")
    destination = parser.parse_args().output
    records = review.read_sources()
    destination.write_text(json.dumps(records, indent=2) + "\n", encoding="utf8", newline="\n")
    for name, row in records.items():
        print(name, row["unchanged_lines"], row["added_or_replaced_lines"], row["reviewed_lines"])
