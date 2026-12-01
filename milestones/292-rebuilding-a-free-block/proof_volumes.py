"""Keep each proof archive small enough to publish and retrieve separately."""
from pathlib import Path
from zipfile import ZipFile, ZIP_STORED

LIMIT = 45_000_000


class ProofVolumes:
    def __init__(self, base):
        self.base = Path(base)
        numbered = sorted(self.base.parent.glob(self.base.stem + "-part-*.zip"))
        self.paths = ([self.base] if self.base.exists() else []) + numbered
        self.locations = {}
        for path in self.paths:
            with ZipFile(path) as archive:
                self.locations.update((name, path.name) for name in archive.namelist())

    def store(self, source):
        name = source.name
        if name in self.locations:
            return self.locations[name]
        # Each new entry adds a local header and a central directory record.
        addition = source.stat().st_size + 2 * len(name.encode("utf8")) + 120
        if addition + 22 > LIMIT:
            raise ValueError(f"Single proof exceeds archive limit: {name}")
        path = self.paths[-1] if self.paths else self.base
        if path.exists() and path.stat().st_size + addition > LIMIT:
            part = 1 if path == self.base else int(path.stem.rsplit("-", 1)[1]) + 1
            path = self.base.with_name(f"{self.base.stem}-part-{part:03d}.zip")
        with ZipFile(path, "a", ZIP_STORED) as archive:
            archive.write(source, name)
        if path not in self.paths:
            self.paths.append(path)
        self.locations[name] = path.name
        return path.name
