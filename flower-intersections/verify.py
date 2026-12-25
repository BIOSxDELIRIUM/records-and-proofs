#!/usr/bin/env python3
"""Checks systems.json from the definition, standard library only. See README.md.

Each entry is [r, k, three lists of triples on the points 0, ..., 2r-1]. With the flower {2i, 2i+1, x}, i = 0, ..., r-1, at one more
point x = 2r every list must become a Steiner triple system STS(2r+1), and any two of the three systems must meet in the same k + r triples.
"""
import itertools, json, os

if not __debug__:
    raise SystemExit('run this without -O: its checks are assert statements')

OPEN = [(6, 6), (7, 9), (7, 14), (7, 15)] + [(9, k) for k in (4, 6, 7, 9, 11, 34, 35)] + [(24, k) for k in range(1, 16)]


def steiner(blocks, v):
    """Every pair of the v points lies in exactly one triple."""
    seen = set()
    for t in blocks:
        if len(set(t)) != 3 or not all(0 <= p < v for p in t):
            return False
        for pair in itertools.combinations(sorted(t), 2):
            if pair in seen:
                return False
            seen.add(pair)
    return len(seen) == v * (v - 1) // 2


with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "systems.json")) as f:
    data = json.load(f)
done = []
for r, k, lists in data:
    flower = {(2 * i, 2 * i + 1, 2 * r) for i in range(r)}
    systems = [flower | {tuple(sorted(t)) for t in L} for L in lists]
    assert len(systems) == 3 and all(steiner(S, 2 * r + 1) for S in systems), (r, k)
    a, b, c = systems
    assert a & b == a & c == b & c and flower <= a & b and len(a & b) == k + r, (r, k)
    done.append((r, k))
    print("r = %2d, k = %2d: three STS(%d) with a common flower, any two meet in the same %d triples" % (r, k, 2 * r + 1, k + r))
assert sorted(done) == sorted(OPEN)
print("ALL %d OPEN CASES SETTLED" % len(OPEN))
