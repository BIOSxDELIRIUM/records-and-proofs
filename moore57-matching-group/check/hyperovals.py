"""The groups between PSL(3,4) and its normaliser on 56 hyperovals, built from scratch.

Projective plane over the field with four elements: 21 points, 21 lines, 168 hyperovals (six points, every line meets them in 0 or 2).
The 56 points of the action are the hyperovals that meet a fixed one in an even number of points. Collineations act on them directly,
a duality sends a hyperoval to the image of its six exterior lines. Writes data/generators.txt for the search program.

usage: python3 check/hyperovals.py [output file]
"""
import sys
from itertools import combinations, product

MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))           # the field {0, 1, w, w^2}, addition is xor
def normal(p):
    lead = next(x for x in p if x); inv = MUL[lead].index(1)
    return tuple(MUL[inv][x] for x in p)
points = sorted({normal(p) for p in product(range(4), repeat=3) if any(p)}); number = {p: i for i, p in enumerate(points)}
def dot(a, b): return MUL[a[0]][b[0]] ^ MUL[a[1]][b[1]] ^ MUL[a[2]][b[2]]
lines = [frozenset(i for i, p in enumerate(points) if dot(l, p) == 0) for l in points]
hyperovals = [s for s in map(frozenset, combinations(range(21), 6)) if all(len(l & s) in (0, 2) for l in lines)]
assert len(points) == 21 and len(hyperovals) == 168
omega = [h for h in hyperovals if len(h & hyperovals[0]) % 2 == 0]; place = {h: i for i, h in enumerate(omega)}
assert len(omega) == 56

def on_points(matrix, frobenius):
    f = (lambda x: MUL[x][x]) if frobenius else (lambda x: x)
    return [number[normal(tuple(MUL[r[0]][f(p[0])] ^ MUL[r[1]][f(p[1])] ^ MUL[r[2]][f(p[2])] for r in matrix))] for p in points]
def collineation(matrix, frobenius=False):
    g = on_points(matrix, frobenius); image = [frozenset(g[x] for x in h) for h in omega]
    return tuple(place[h] for h in image) if all(h in place for h in image) else None
def duality(matrix):
    g = on_points(matrix, False); image = [frozenset(g[j] for j, l in enumerate(lines) if not l & h) for h in omega]
    return tuple(place[h] for h in image) if all(h in place for h in image) else None
def shear(i, j, a): return [[1 if r == s else a if (r, s) == (i, j) else 0 for s in range(3)] for r in range(3)]
diagonals = [[[a, 0, 0], [0, b, 0], [0, 0, 1]] for a in (1, 2, 3) for b in (1, 2, 3)]
simple = [collineation(shear(i, j, a)) for i in range(3) for j in range(3) if i != j for a in (1, 2)]
field = next(g for g in (collineation(m, True) for m in diagonals) if g)
dual = next(g for g in (duality(m) for m in diagonals) if g)

def times(a, b): return tuple([a[x] for x in b])                          # first b, then a
def closure(gens):
    seen = {tuple(range(56))}; group = list(seen)
    for g in group:
        for s in gens:
            h = times(s, g)
            if h not in seen: seen.add(h); group.append(h)
    return group
def order(g):
    n, h, e = 1, g, tuple(range(56))
    while h != e: h = times(g, h); n += 1
    return n

if __name__ == "__main__":
    assert all(simple) and field and dual
    L = closure(simple); N = closure(simple + [field, dual]); inside = set(L)
    orders = [len(L)] + [len(closure(simple + [g])) for g in (field, dual, times(field, dual))] + [len(N)]
    assert orders == [20160, 40320, 40320, 40320, 80640], orders
    for g in simple + [field, dual]:                                      # L is normal in N
        back = tuple(sorted(range(56), key=g.__getitem__)); assert all(times(times(g, s), back) in inside for s in simple)
    fixing = [g for g in L if g[0] == 0]; orbits, left = [], set(range(56))
    while left: o = {g[min(left)] for g in fixing}; orbits.append(len(o)); left -= o
    assert sorted(orbits) == [1, 10, 45]                                  # a block containing a point has 1, 11, 46 or 56 elements: primitive
    free = [g for g in L if all(g[x] != x for x in range(56))]; classes, left = [], set(free)
    while left:
        g = next(iter(left)); cls = {g}; todo = [g]
        for h in todo:
            for s in simple + [field, dual]:
                back = [0] * 56
                for x in range(56): back[s[x]] = x
                k = tuple([s[h[y]] for y in back])
                if k not in cls: cls.add(k); todo.append(k)
        classes.append((len(cls), order(g))); left -= cls
    assert sorted(classes) == [(2520, 4), (5760, 7)], classes
    out = sys.argv[1] if len(sys.argv) > 1 else "data/generators.txt"
    with open(out, "w") as f:
        f.write(f"{len(simple) + 2}\n" + "".join(" ".join(map(str, g)) + "\n" for g in simple + [field, dual]))
    print("21 points, 168 hyperovals, 56 in the orbit")
    print("group orders: PSL(3,4)", orders[0], " three extensions of degree two", *orders[1:4], " normaliser", orders[4])
    print("orbits of a point stabiliser in PSL(3,4):", *sorted(orbits), " (primitive)")
    print("permutations without fixed points in PSL(3,4): 2520 of order 4 and 5760 of order 7, two classes under the normaliser")
    print("HYPEROVAL GROUPS PASSED")
