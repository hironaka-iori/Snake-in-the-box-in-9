"""Compare both complete sources to their last published full reading at Round 322."""
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
MILESTONES = HERE.parents[1]
spec = spec_from_file_location("source_review", MILESTONES / "302-local-arm-words/review/source_review.py")
review = module_from_spec(spec)
spec.loader.exec_module(review)
review.coverage.BASE = "c7936b87fa29d01ebc70da12e870895ef8dd2819"
review.PREVIOUS = MILESTONES / "322-shortening-the-retained-arm/review/source-coverage.json"


if __name__ == "__main__":
    result = review.read_sources()
    (HERE / "source-coverage.json").write_text(json.dumps(result, indent=2)+"\n", encoding="utf8", newline="\n")
    for name, row in result.items():
        print(name, row["unchanged_lines"], row["added_or_replaced_lines"], row["reviewed_lines"],
              row["ref_labels"], row["bibliography_keys"])
