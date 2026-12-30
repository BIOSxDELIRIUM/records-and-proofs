#!/usr/bin/env python3
"""Refresh points/, lean/ and the README table from the public Heilbronn table.

GitHub runs this every three hours (.github/workflows/refresh.yml): new entries of the lab appear,
entries improved by other people disappear. Between two runs the list can be out of date.
An entry counts as the lab's when the credit line of the table names BIOSxDELIRIUM.

    python3 heilbronn/update.py PATH_TO_A_CLONE_OF_heilbronn-site
"""
import json
import re
import sys
from datetime import datetime, timezone
from tempfile import TemporaryDirectory
from pathlib import Path

if __name__ == "__main__" and sys.flags.isolated:
    sys.path.insert(0, str(Path(__file__).resolve().parent))
from certify import REFERENCE, certificate, reference_ok
from verify import check, table_fields, verify_readme

HERE = Path(__file__).resolve().parent
README = HERE.parent / "README.md"
LAB = "BIOSxDELIRIUM"


def credited(name):
    return isinstance(name, str) and re.search(r"(?<![\w-])" + re.escape(LAB) + r"(?![\w-])", name) is not None


def standing(site):
    for path in sorted((site / "data/canonical").glob("*/n*.json"), key=lambda p: (p.parent.name, int(p.stem[1:]))):
        d = json.loads(path.read_text())
        if credited(((d.get("credit") or {}).get("found") or {}).get("name", "")):
            value = d["value"]["decimal"]
            shape, n = d["variant"], d["n"]
            if type(n) is not int or path.parent.name != shape or path.name != f"n{n}.json":
                raise ValueError(f"mismatched source path, size or shape: {path}")
            assert shape in ("circle", "convex", "square", "triangle") and re.fullmatch(r"0\.\d+", value), path
            assert all(re.fullmatch(r"-?\d+(\.\d+)?", c) for p in d["points"] for c in p), path
            yield shape, n, value, d["frame"], d["points"]


def prepare(rows, tmp):
    """Validate the complete candidate snapshot before changing any public files."""
    if not rows:
        raise ValueError("no current credits in source")
    points, proofs, display = {}, {}, {}
    for shape, n, value, frame, coords in rows:
        if shape not in ("circle", "convex", "square", "triangle") or n < 3:
            raise ValueError("invalid shape or size")
        name = f"{shape}-n{n:03d}.json"
        if name in points:
            raise ValueError(f"duplicate table entry: {name}")
        source = f"https://github.com/tejstead/heilbronn-site/blob/main/data/canonical/{shape}/n{n}.json"
        payload = {"variant": shape, "n": n, "frame": frame, "value": value, "points": coords, "source": source}
        points[name] = (json.dumps(payload, indent=1) + "\n").encode("utf-8")
        path = tmp / name
        path.write_bytes(points[name])
        _, _, display[shape, n] = check(path)
        proof, text = certificate(path)
        if proof != f"{shape.capitalize()}{n}.lean" or proof in proofs:
            raise ValueError(f"invalid or repeated certificate name for {name}")
        proofs[proof] = text.encode("utf-8")
    return points, proofs, display


def write_changed(path, content):
    if not path.exists() or path.read_bytes() != content:
        path.write_bytes(content)


def main(site):
    rows = list(standing(site))
    assert rows, "the lab name was not found in the table: refusing to empty the list"
    reference_ok(HERE / "lean")
    with TemporaryDirectory() as folder:
        points, proofs, display = prepare(rows, Path(folder))

    # Only retire files owned by the table. Preserve the checked historical example.
    old_files = []
    for folder, pattern, names, valid in (
        ("points", "*.json", points, r"(circle|convex|square|triangle)-n[0-9]+\.json"),
        ("lean", "*.lean", proofs, r"(Circle|Convex|Square|Triangle)[0-9]+\.lean"),
    ):
        for file in (HERE / folder).glob(pattern):
            if folder == "lean" and file.name == REFERENCE:
                continue
            if not re.fullmatch(valid, file.name) or file.is_symlink():
                raise ValueError(f"unexpected file in {folder}: {file.name}")
            if file.name not in names:
                if folder == "points":
                    # Missing data is not evidence that another contributor took the row.
                    shape, number = file.stem.split("-n")
                    src = site / "data/canonical" / shape / f"n{int(number)}.json"
                    if not src.is_file():
                        raise ValueError(f"missing table row for {file.name}")
                    entry = json.loads(src.read_text())
                    owner = ((entry.get("credit") or {}).get("found") or {}).get("name")
                    if (entry.get("variant") != shape or type(entry.get("n")) is not int
                            or entry["n"] != int(number) or not isinstance(owner, str)
                            or not owner.strip() or credited(owner)):
                        raise ValueError(f"unconfirmed retirement of {file.name}")
                old_files.append(file)
    fields = table_fields(display)
    text = README.read_text()
    if not re.search(r"<!--day-->.*?<!--/day-->", text):
        raise ValueError("missing date marker in README.md")
    for name, new in fields.items():
        text, hits = re.subn(rf"<!--{name}-->.*?<!--/{name}-->", lambda _: f"<!--{name}-->{new}<!--/{name}-->", text, flags=re.S)
        assert hits, f"marker {name} is missing in README.md"
        if not hits:
            raise ValueError(f"missing {name} marker in README.md")
    verify_readme(text, display)
    for name, content in points.items():
        write_changed(HERE / "points" / name, content)
    for name, content in proofs.items():
        write_changed(HERE / "lean" / name, content)
    for file in old_files:
        file.unlink()
    old = README.read_text()
    if text != old:
        text = re.sub(r"<!--day-->.*?<!--/day-->", f"<!--day-->{datetime.now(timezone.utc):%d %B %Y}<!--/day-->", text)
        README.write_text(text)
    print(f"{len(rows)} standing records ({fields['shapes']}), {len(proofs)} with a Lean certificate source")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
