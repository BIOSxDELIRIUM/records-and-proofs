"""Counts crossings of K_n drawn with straight edges: 4-subsets in convex position. usage: python3 verify.py"""
from math import comb
from pathlib import Path

if not __debug__:
    raise SystemExit('run this without -O: its checks are assert statements')

here = Path(__file__).resolve().parent
for n, claimed in ((46, 59456), (74, 426372), (86, 789868)):
    pts = [tuple(map(int, line.split())) for line in (here / f"points-{n}.txt").read_text().splitlines()]
    assert len(set(pts)) == len(pts) == n
    inside = 0                                          # pairs (p, triangle of the other points that contains p)
    for p in pts:
        rays = [(x - p[0], y - p[1]) for x, y in pts if (x, y) != p]
        outside = 0
        for u in rays:
            left = 0
            for v in rays:
                turn = u[0] * v[1] - u[1] * v[0]
                assert turn != 0 or u is v, "three points on a line"
                left += turn > 0
            outside += comb(left, 2)
        inside += comb(n - 1, 3) - outside
    crossings = comb(n, 4) - inside                     # a 4-subset is convex or has exactly one point inside
    assert crossings == claimed, (n, crossings)
    print(f"OK: {n} points, {crossings} crossings")
