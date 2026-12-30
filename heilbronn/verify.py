#!/usr/bin/env python3
"""Exact check of every configuration in points/. No dependencies, no floating point.

For each file: the points lie in the container, every triple is measured, and the smallest triangle
gives the stated value within its last decimal and at most 10^-18. Normalisation follows
math.tejstead.com/heilbronn: square and triangle containers have area 1, the convex value is divided
by the area of the hull, the circle value is divided by pi (enclosed between two fractions).

    python3 verify.py                 check coordinates, certificate sources and public table
    python3 verify.py circle-n033     check one configuration
"""
import json
import re
import sys
from fractions import Fraction
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
PI_LOW = Fraction(314159265358979323846264338327950288419716939937510, 10**50)     # 50 decimals of pi, cut off
PI_HIGH = PI_LOW + Fraction(1, 10**50)


class Wrong(Exception):
    """The file does not prove what it states."""


def need(condition, reason):                # not assert: python3 -O would skip it
    if not condition:
        raise Wrong(reason)


def cross(o, a, b):
    return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])


def hull_area2(points):
    def half(seq):
        chain = []
        for p in seq:
            while len(chain) > 1 and cross(chain[-2], chain[-1], p) <= 0:
                chain.pop()
            chain.append(p)
        return chain[:-1]

    s = sorted(points)
    h = half(s) + half(s[::-1])
    return sum(h[i][0] * h[(i + 1) % len(h)][1] - h[(i + 1) % len(h)][0] * h[i][1] for i in range(len(h)))


def decimals(text):
    return len(text.partition(".")[2])


def decimal18(value):
    """Round a nonnegative certified rational lower bound down, including carry cases."""
    whole, rest = divmod(int(value * 10**18), 10**18)
    return f"{whole}.{rest:018d}"


def table_fields(display):
    """Derive the published table and counts from checked values in one place."""
    parts, counts = [], []
    for shape in ("circle", "convex", "square", "triangle"):
        sizes = sorted(n for (s, n) in display if s == shape)
        if not sizes:
            continue
        counts.append(f"{shape} {len(sizes)}")
        lines = [
            f"| {n} | {decimal18(display[shape, n])} | [yes](heilbronn/lean/{shape.capitalize()}{n}.lean) |"
            for n in sizes
        ]
        parts.append(f"### {shape.capitalize()}\n\n| n | value | Lean certificate |\n|---|---|---|\n" + "\n".join(lines))
    total = str(len(display))
    return {"count": total, "shapes": ", ".join(counts), "lean": total,
            "table": "\n" + "\n\n".join(parts) + "\n"}


def verify_readme(text, display):
    for marker, value in table_fields(display).items():
        found = re.findall(rf"<!--{marker}-->(.*?)<!--/{marker}-->", text, re.S)
        need(found and all(x == value for x in found), f"incorrect README {marker}")
        if marker == "table":
            need(len(found) == 1, "repeated README table")


def check(path):
    """(shape, n, lower bound, upper bound) of the exact value; the two bounds differ only for the circle."""
    d = json.loads(path.read_text())
    need(isinstance(d["value"], str) and re.fullmatch(r"0\.[0-9]+", d["value"]),
         "expected a plain decimal value")
    need(type(d["n"]) is int and d["n"] >= 3, "invalid point count")
    need(isinstance(d["points"], list) and all(isinstance(p, list) and len(p) == 2 and all(
        isinstance(c, str) and re.fullmatch(r"-?[0-9]+(?:\.[0-9]+)?", c) for c in p
    ) for p in d["points"]), "invalid coordinate")
    scale = 10 ** max(decimals(c) for p in d["points"] for c in p)
    exact = [[Fraction(c) * scale for c in p] for p in d["points"]]
    need(all(len(p) == 2 and p[0].denominator == p[1].denominator == 1 for p in exact), "a coordinate is not a plain decimal")
    p = [(int(x), int(y)) for x, y in exact]
    inside = {
        "square": lambda x, y: 0 <= x <= scale and 0 <= y <= scale,
        "triangle": lambda x, y: x >= 0 and y >= 0 and x + y <= scale,
        "circle": lambda x, y: x * x + y * y <= scale * scale,
        "convex": lambda x, y: True,
    }[d["variant"]]
    need(len(set(p)) == len(p) == d["n"], "wrong number of points")
    need(all(inside(x, y) for x, y in p), "a point lies outside the container")
    m = min(abs(cross(a, b, c)) for a, b, c in combinations(p, 3))      # twice the smallest area, scaled
    need(m > 0, "three points lie on a line")
    unit = scale * scale
    low, high = {
        "square": lambda: (Fraction(m, 2 * unit),) * 2,
        "triangle": lambda: (Fraction(m, unit),) * 2,
        "circle": lambda: (Fraction(m, 2 * unit) / PI_HIGH, Fraction(m, 2 * unit) / PI_LOW),
        "convex": lambda: (Fraction(m, hull_area2(p)),) * 2,
    }[d["variant"]]()
    stated, last = Fraction(d["value"]), Fraction(1, 10 ** decimals(d["value"]))
    need(stated > 0, "expected a positive value")
    need(decimal18(low) == decimal18(high), "ambiguous final displayed digit")
    last = min(last, Fraction(1, 10**18))
    need(stated - last <= low and high <= stated + last, "the stated value %s is not the smallest triangle" % d["value"])
    return d["variant"], d["n"], low


if __name__ == "__main__":
    want = sys.argv[1:]
    files = [f for f in sorted((HERE / "points").glob("*.json")) if not want or f.stem in want]
    display = {}
    bad = 0
    for f in files:
        try:
            shape, n, value = check(f)
            need((shape, n) not in display, "duplicate configuration")
            display[shape, n] = value
            print(f"ok  {shape:8} n={n:<3} >= {decimal18(value)}")
        except (Wrong, ValueError, KeyError, TypeError) as e:
            bad += 1
            print(f"BAD {f.stem}: {e}")
    if not want and files and not bad:
        # Check the exact stated configurations, including omissions and stale proofs.
        # Lean itself still has to compile each file in the separate kernel job.
        if sys.flags.isolated:
            sys.path.insert(0, str(HERE))
        from certify import verify_index
        matched = verify_index(files, HERE / "lean")
        verify_readme((HERE.parent / "README.md").read_text(encoding="utf-8"), display)
        print(f"{matched} current certificate sources match the point files")
    print(f"{len(files) - bad} of {len(files)} configurations verified")
    sys.exit(bool(bad) or not files)
