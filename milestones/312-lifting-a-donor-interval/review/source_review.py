"""Apply the manuscript comparison to the previous published, reviewed baseline."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
MILESTONES = HERE.parents[1]
old = MILESTONES / "302-local-arm-words/review/source_review.py"
spec = spec_from_file_location("previous_review", old)
review = module_from_spec(spec)
spec.loader.exec_module(review)
review.coverage.BASE = "85616cff71d0d19f092c95f503f8333877088830"
review.PREVIOUS = MILESTONES / "304-missing-windows/source-coverage.json"


if __name__ == "__main__":
    result = review.read_sources()
    (HERE / "source-coverage.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    for name, row in result.items():
        print(name, row["unchanged_lines"], row["added_or_replaced_lines"], row["reviewed_lines"])
