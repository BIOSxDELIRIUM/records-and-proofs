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
from datetime import date
from itertools import combinations
from math import pi
from pathlib import Path

from verify import cross, hull_area2

HERE = Path(__file__).resolve().parent
README = HERE.parent / "README.md"
LAB = "BIOSxDELIRIUM"


def standing(site):
    for path in sorted((site / "data/canonical").glob("*/n*.json"), key=lambda p: (p.parent.name, int(p.stem[1:]))):
        d = json.loads(path.read_text())
        if LAB in ((d.get("credit") or {}).get("found") or {}).get("name", ""):
            value = d["value"]["decimal"]
            shape, n = d["variant"], int(d["n"])
            assert shape in ("circle", "convex", "square", "triangle") and re.fullmatch(r"0\.\d+", value), path
            assert all(re.fullmatch(r"-?\d+(\.\d+)?", c) for p in d["points"] for c in p), path
            yield shape, n, value, d["frame"], d["points"]


def lean_value(path, shape):
    text = path.read_text()
    block = re.search(r"def pts[^\[]*\[(.*?)\]", text, re.S).group(1)
    p = [(int(a), int(b)) for a, b in re.findall(r"\((-?\d+), (-?\d+)\)", block)]
    m, unit = min(abs(cross(*t)) for t in combinations(p, 3)), 10**34
    return {"square": m / 2 / unit, "triangle": m / unit, "circle": m / 2 / unit / pi, "convex": m / hull_area2(p)}[shape]


def main(site):
    rows = list(standing(site))
    assert rows, "the lab name was not found in the table: refusing to empty the list"
    keep = set()
    for shape, n, value, frame, points in rows:
        f = HERE / "points" / f"{shape}-n{n:03d}.json"
        keep.add(f.name)
        source = f"https://github.com/tejstead/heilbronn-site/blob/main/data/canonical/{shape}/n{n}.json"
        f.write_text(json.dumps({"variant": shape, "n": n, "frame": frame, "value": value, "points": points, "source": source}, indent=1) + "\n")
    for f in (HERE / "points").glob("*.json"):
        if f.name not in keep:
            f.unlink()
    now, proved = {(s, n): float(v) for s, n, v, *_ in rows}, set()
    for f in (HERE / "lean").glob("*.lean"):
        shape, n = re.fullmatch(r"([A-Z][a-z]+)(\d+)", f.stem).groups()
        key = (shape.lower(), int(n))
        if key in now and abs(lean_value(f, key[0]) - now[key]) <= 1e-9 * now[key]:
            proved.add(key)
        else:
            f.unlink()
    parts, counts = [], []
    for shape in ("circle", "convex", "square", "triangle"):
        mine = [(n, v) for s, n, v, *_ in rows if s == shape]
        if mine:
            counts.append(f"{shape} {len(mine)}")
            lines = [f"| {n} | {v[:20]} | " + (f"[yes](heilbronn/lean/{shape.capitalize()}{n}.lean)" if (shape, n) in proved else "") + " |" for n, v in mine]
            parts.append(f"### {shape.capitalize()}\n\n| n | value | Lean certificate |\n|---|---|---|\n" + "\n".join(lines))
    text = README.read_text()
    for name, new in (("count", str(len(rows))), ("shapes", ", ".join(counts)), ("lean", str(len(proved))), ("table", "\n" + "\n\n".join(parts) + "\n")):
        text, hits = re.subn(rf"<!--{name}-->.*?<!--/{name}-->", lambda _: f"<!--{name}-->{new}<!--/{name}-->", text, flags=re.S)
        assert hits, f"marker {name} is missing in README.md"
    old = README.read_text()
    if text != old:
        text = re.sub(r"<!--day-->.*?<!--/day-->", f"<!--day-->{date.today():%d %B %Y}<!--/day-->", text)
        README.write_text(text)
    print(f"{len(rows)} standing records ({', '.join(counts)}), {len(proved)} with a Lean certificate")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
