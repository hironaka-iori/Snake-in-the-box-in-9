"""Free-order full-cube paths through first visits at a sparser set of projected indices."""
import argparse
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

from anchor_set import HERE, first_visits, search_selected


def integers(specification):
    if specification == "none":
        return []
    return sorted({int(s) for s in specification.split(",")})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("stride", "indices"))
    parser.add_argument("selection", help="stride, or comma-separated exact indices")
    parser.add_argument("loss", help="maximum old vertices omitted, or all")
    parser.add_argument("seconds", type=int, help="search allowance per case")
    parser.add_argument("--target", type=int, default=192, help="minimum edge length")
    parser.add_argument("--residues", help="comma-separated subset of stride offsets; default is every offset")
    parser.add_argument("--output-dir", type=Path, default=HERE / "sparse")
    args = parser.parse_args()
    original, first = first_visits()
    try:
        loss = None if args.loss == "all" else int(args.loss)
        if (loss is not None and loss < 0) or args.seconds <= 0 or args.target < 1:
            raise ValueError("Use a nonnegative loss, positive time and positive edge length.")
        cases = []
        if args.mode == "stride":
            stride = int(args.selection)
            if not 1 <= stride <= len(first):
                raise ValueError("Stride is outside the projection.")
            offsets = list(range(stride)) if args.residues is None else integers(args.residues)
            if not offsets or not all(0 <= v < stride for v in offsets):
                raise ValueError("Choose one or more residues from 0 through stride minus one.")
            for residue in offsets:
                indices = sorted({0, len(first)-1, *range(residue, len(first), stride)})
                cases.append((f"stride-{stride}-r{residue}", dict(stride=stride, residue=residue), indices))
        else:
            if args.residues is not None:
                raise ValueError("Residues apply only to stride selection.")
            indices = integers(args.selection)
            if not all(0 <= i < len(first) for i in indices):
                raise ValueError("An explicit index is outside the projection.")
            digest = sha256(",".join(map(str, indices)).encode("ascii")).hexdigest()
            cases.append(("indices-"+digest[:24], dict(indices_sha256=digest), indices))
    except ValueError as error:
        parser.error(str(error))
    for label, fields, indices in cases:
        anchors = {first[i] for i in indices}
        fields.update(case=label, projected_indices=indices)
        with TemporaryDirectory() as work:
            row = search_selected(original, anchors, label, loss, args.target, args.seconds,
                                  Path(work), args.output_dir.resolve(), fields)
        print(label, len(anchors), row["status"], len(row["cycles"]), row.get("length"), flush=True)
        if row.get("length", 0) >= 192:
            break
