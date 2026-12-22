#!/usr/bin/env python3
"""Exact check of every configuration in points/. No dependencies, no floating point.

For each file: the points lie in the container, every triple is measured, and the smallest triangle
gives the stated value up to one unit in its last decimal. Normalisation follows
math.tejstead.com/heilbronn: square and triangle containers have area 1, the convex value is divided
by the area of the hull, the circle value is divided by pi (enclosed between two fractions).

    python3 verify.py                 check everything
    python3 verify.py circle-n057     check one configuration
"""
import json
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


def check(path):
    """(shape, n, lower bound, upper bound) of the exact value; the two bounds differ only for the circle."""
    d = json.loads(path.read_text())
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
    need(stated - last <= low and high <= stated + last, "the stated value %s is not the smallest triangle" % d["value"])
    return d["variant"], d["n"], low


if __name__ == "__main__":
    want = sys.argv[1:]
    files = [f for f in sorted((HERE / "points").glob("*.json")) if not want or f.stem in want]
    bad = 0
    for f in files:
        try:
            shape, n, value = check(f)
            print(f"ok  {shape:8} n={n:<3} >= 0.{int(value * 10**18):018d}")
        except (Wrong, ValueError, KeyError, TypeError) as e:
            bad += 1
            print(f"BAD {f.stem}: {e}")
    print(f"{len(files) - bad} of {len(files)} configurations verified")
    sys.exit(bool(bad) or not files)
