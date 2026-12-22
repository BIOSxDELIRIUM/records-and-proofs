#!/usr/bin/env python3
"""Exact check of every configuration in points/. No dependencies, integer arithmetic only.

For each file: the points lie in the container, every triple is measured, and the smallest
triangle gives the stated value. Normalisation follows math.tejstead.com/heilbronn:
square and triangle containers have area 1, the convex value is divided by the area of the
hull, the circle value is divided by pi.

    python3 verify.py                 check everything
    python3 verify.py circle-n057     check one configuration
"""
import json
import sys
from fractions import Fraction
from itertools import combinations
from math import pi
from pathlib import Path

HERE = Path(__file__).resolve().parent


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


def check(path):
    d = json.loads(path.read_text())
    q = [(Fraction(x), Fraction(y)) for x, y in d["points"]]
    scale = 1
    for x, y in q:
        for c in (x, y):
            scale = max(scale, c.denominator)
    if any(scale % c.denominator for p in q for c in p):
        scale = 10 ** max(len(s.split(".")[-1]) for p in d["points"] for s in p)
    p = [(int(x * scale), int(y * scale)) for x, y in q]
    assert all(Fraction(a, scale) == b for u, v in zip(p, q) for a, b in zip(u, v)), "scaling is not exact"
    inside = {
        "square": lambda x, y: 0 <= x <= scale and 0 <= y <= scale,
        "triangle": lambda x, y: x >= 0 and y >= 0 and x + y <= scale,
        "circle": lambda x, y: x * x + y * y <= scale * scale,
        "convex": lambda x, y: True,
    }[d["variant"]]
    assert len(set(p)) == len(p) == d["n"], "wrong number of points"
    assert all(inside(x, y) for x, y in p), "a point lies outside the container"
    m = min(abs(cross(a, b, c)) for a, b, c in combinations(p, 3))  # twice the smallest area, scaled
    unit = scale * scale
    value = {
        "square": lambda: Fraction(m, 2 * unit),
        "triangle": lambda: Fraction(m, unit),
        "circle": lambda: m / (2 * unit) / pi,
        "convex": lambda: Fraction(m, hull_area2(p)),
    }[d["variant"]]()
    ok = abs(float(value) - float(d["value"])) <= 2e-15 + 1e-12 * float(d["value"])
    return d["variant"], d["n"], float(value), ok


if __name__ == "__main__":
    want = sys.argv[1:]
    files = [f for f in sorted((HERE / "points").glob("*.json")) if not want or f.stem in want]
    bad = 0
    for f in files:
        shape, n, value, ok = check(f)
        bad += not ok
        print(f"{'ok ' if ok else 'BAD'} {shape:8} n={n:<3} {value:.16g}")
    print(f"{len(files) - bad} of {len(files)} configurations verified")
    sys.exit(bool(bad) or not files)
