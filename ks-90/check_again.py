#!/usr/bin/env python3
"""Second check of the same set, written separately from check.py. Exact numbers a + b*sqrt(5) with rational a, b; standard library only.
usage: python3 check_again.py rays.txt"""
import re, sys
from fractions import Fraction as F
from itertools import combinations

class Q5:                                                          # a + b*sqrt(5)
    __slots__ = "a", "b"
    def __init__(s, a, b=0): s.a, s.b = F(a), F(b)
    def __add__(s, o): return Q5(s.a + o.a, s.b + o.b)
    def __sub__(s, o): return Q5(s.a - o.a, s.b - o.b)
    def __mul__(s, o): return Q5(s.a * o.a + 5 * s.b * o.b, s.a * o.b + s.b * o.a)
    def inverse(s): n = s.a * s.a - 5 * s.b * s.b; return Q5(s.a / n, -s.b / n)
    def key(s): return s.a, s.b
    def zero(s): return s.a == 0 == s.b

PHI, HALF, NIL, ONE = Q5(F(1, 2), F(1, 2)), Q5(F(1, 2)), Q5(0), Q5(1)
R = [[HALF * (PHI - ONE), HALF * (NIL - PHI), HALF], [HALF * PHI, HALF, HALF * (PHI - ONE)], [NIL - HALF, HALF * (PHI - ONE), HALF * PHI]]
dot = lambda u, v: u[0] * v[0] + u[1] * v[1] + u[2] * v[2]
turn = lambda v: tuple(dot(r, v) for r in R)

def number(t):
    m = re.fullmatch(r"([+-]?\d+)([+-]\d+)\*phi", t); return Q5(int(m[1])) + Q5(int(m[2])) * PHI

def line(v):                                                       # a direction up to a factor: divide by the first nonzero coordinate
    f = next(c for c in v if not c.zero()).inverse(); return tuple((c * f).key() for c in v)

def colouring(near, triples, gone=0):
    """A choice of directions with exactly one in every triple and no two orthogonal, or None. Bit masks, plain backtracking."""
    def go(one, zero):
        while True:
            best, changed = None, False
            for t in triples:
                free = [x for x in t if not zero >> x & 1]; chosen = [x for x in t if one >> x & 1]
                if len(chosen) > 1 or not free: return None
                if chosen: continue
                if len(free) == 1:
                    if near[free[0]] & one: return None
                    one |= 1 << free[0]; zero |= near[free[0]]; changed = True
                elif best is None or len(free) < len(best): best = free
            if one & zero: return None
            if not changed: break
        if best is None: return one
        for x in best:
            r = go(one | 1 << x, zero | near[x])
            if r is not None: return r
            zero |= 1 << x
        return None
    return go(0, gone)

def main(name):
    V = [tuple(map(number, l.split())) for l in open(name) if l.strip() and not l.startswith("#")]; n = len(V)
    at = {line(v): i for i, v in enumerate(V)}; assert len(at) == n, "a direction is listed twice"
    for i in range(3):
        for j in range(3): assert sum((R[k][i] * R[k][j] for k in range(3)), NIL).key() == (int(i == j), 0), "R is not orthogonal"
    assert (R[0][0] + R[1][1] + R[2][2]).key() == PHI.key()        # trace phi = 1 + 2 cos 72; a reflection cannot have a trace above 1, so R is a turn by 72 degrees
    image = [at[line(turn(v))] for v in V]                         # a KeyError here would mean that R leads out of the set
    orbits, seen = [], set()
    for i in range(n):
        if i in seen: continue
        o = [i]
        while image[o[-1]] != i: o.append(image[o[-1]])
        orbits.append(o); seen |= set(o)
    pairs = [(i, j) for i, j in combinations(range(n), 2) if dot(V[i], V[j]).zero()]; near = [0] * n
    for i, j in pairs: near[i] |= 1 << j; near[j] |= 1 << i
    triples = [(i, j, k) for i, j in pairs for k in range(j + 1, n) if near[i] >> k & 1 and near[j] >> k & 1]
    loose = sum(all(not (i in t and j in t) for t in triples) for i, j in pairs); assert (n, len(pairs), len(triples), loose) == (90, 230, 50, 80)
    print(n, "directions, orbits of sizes", sorted({len(o) for o in orbits}), "count", len(orbits), "|", len(pairs), "orthogonal pairs,", len(triples), "orthogonal triples;", loose, "pairs lie in no triple")
    assert colouring(near, triples) is None; print("no consistent choice exists")
    for o in orbits:                                               # by the symmetry one direction of every orbit is enough
        x = o[0]; T = [t for t in triples if x not in t]; c = colouring(near, T, 1 << x)
        assert c is not None and not c >> x & 1 and all(sum(c >> y & 1 for y in t) == 1 for t in T) and all(not (c >> i & 1 and c >> j & 1) for i, j in pairs)
    print("take away any single direction and a consistent choice appears: the set is critical"); print("ALL CHECKS PASSED")

if __name__ == "__main__": main(sys.argv[1])
