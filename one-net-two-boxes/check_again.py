#!/usr/bin/env python3
"""Second check, written separately from check.py. A real box is rolled over the paper: every square of the paper must meet its own square of the
box, and two squares that touch on the paper must be reached from one another by the same roll. Standard library only.
usage: python3 check_again.py NET.txt 1x2x14 2x2x10     one sheet and its boxes
       python3 check_again.py                           every sheet of this folder"""
import sys
from pathlib import Path
from itertools import permutations, product

def turns():                                                       # the 48 ways to hold a box: signed permutations of the axes
    for p in permutations(range(3)):
        for s in product((1, -1), repeat=3): yield p, s

def place(hold, v): p, s = hold; return tuple(s[i] * v[p[i]] for i in range(3))

class Box:
    """A box standing on the table z = 0: hold tells how the axes of the box lie in the room, at is where its corner (0,0,0) is. Doubled coordinates."""
    def __init__(b, size, hold, at): b.size, b.hold, b.at = size, hold, at
    def span(b): e = place(b.hold, [2 * d for d in b.size]); return [(min(b.at[i], b.at[i] + e[i]), max(b.at[i], b.at[i] + e[i])) for i in range(3)]
    def covers(b, x, y): (a, c), (d, e), _ = b.span(); return a < 2 * x + 1 < c and d < 2 * y + 1 < e
    def square(b, x, y):                                           # which square of the box touches the table at (x, y), in the coordinates of the box
        w = (2 * x + 1 - b.at[0], 2 * y + 1 - b.at[1], -b.at[2]); p, s = b.hold; r = [0] * 3
        for i in range(3): r[p[i]] = s[i] * w[i]
        return tuple(r)
    def roll(b, axis, way):                                        # over its lower edge towards way = +1 or -1 along x (axis 0) or y (axis 1)
        lo, hi = b.span()[axis]; edge = hi if way > 0 else lo; p, s = list(b.hold[0]), list(b.hold[1]); at = list(b.at)
        # a quarter turn about the line (axis = edge, z = 0): new axis coordinate = edge + way * z, new z = way * (edge - old axis coordinate)
        q, t = p[:], s[:]; q[axis], t[axis] = p[2], way * s[2]; q[2], t[2] = p[axis], -way * s[axis]
        at[axis], at[2] = edge + way * b.at[2], way * (edge - b.at[axis]); return Box(b.size, (tuple(q), tuple(t)), tuple(at))
    def key(b): return b.hold, b.at

def folds(net, size):
    net = set(net); a, b, c = size
    if len(net) != 2 * (a * b + b * c + a * c): return False
    x0, y0 = min(net)
    for hold in turns():
        far = place(hold, [2 * d for d in size]); wide, deep = abs(far[0]), abs(far[1])
        for i in range(0, wide, 2):
            for j in range(0, deep, 2):                            # the box stands on the first square with that square at (i, j) of its bottom
                corner = (2 * x0 - i + (0 if far[0] > 0 else wide), 2 * y0 - j + (0 if far[1] > 0 else deep), 0 if far[2] > 0 else -far[2])
                start = Box(size, hold, corner); assert start.covers(x0, y0) and start.span()[2][0] == 0
                seen, todo, good = {(x0, y0): start}, [(x0, y0)], True
                while todo and good:
                    x, y = todo.pop(); box = seen[x, y]
                    for axis, way in ((0, 1), (0, -1), (1, 1), (1, -1)):
                        n = (x + way * (axis == 0), y + way * (axis == 1))
                        if n not in net: continue
                        nb = box if box.covers(*n) else box.roll(axis, way)
                        if n in seen: good = seen[n].key() == nb.key()
                        else: seen[n] = nb; todo.append(n)
                        if not good: break
                if good and len(seen) == len(net) and len({seen[c].square(*c) for c in net}) == len(net): return True
    return False

def report(file, names):
    net = [tuple(map(int, t.split(","))) for t in Path(file).read_text().split()]; assert len(set(net)) == len(net), "a square is listed twice"
    ok = True
    for name in names:
        r = folds(net, tuple(map(int, name.split("x")))); ok &= r; print(len(net), "squares,", name, "folds" if r else "DOES NOT FOLD")
    return ok

if __name__ == "__main__":
    if len(sys.argv) > 1: sys.exit(not report(sys.argv[1], sys.argv[2:]))
    here = Path(__file__).resolve().parent; jobs = [(here / "net-88.txt", ["1x2x14", "2x2x10"])] + [(f, f.stem.split("_")[1:]) for f in sorted((here / "nets").glob("*.txt"))]
    good = all([report(*j) for j in jobs]) and not folds([tuple(map(int, t.split(","))) for t in (here / "net-88.txt").read_text().split()], (1, 4, 8))
    print("ALL SHEETS FOLD, and a box that must not fold does not" if good else "FAILED"); sys.exit(not good)
