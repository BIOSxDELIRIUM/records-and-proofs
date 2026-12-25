"""The case Z = {0} with |A| >= 64, split into parts. Prints one line per part: the exact set of A in one class modulo 5.

By (2) and (3) of the README A has at most 16 elements in the class 0 modulo 5 and at most 13 in each other class, together 68.
If |A| >= 64, at most four elements are missing in five classes, so one class is full: 16 elements in the class 0, or 13 in a
class i, and multiplication by a unit takes i to 1. The full sets are listed up to the maps x -> u*x + 25*b that keep the class."""
import itertools
P25 = {frozenset((a + j*d) % 25 for j in range(5)) for a in range(25) for d in range(1, 25)}
T = [p for p in P25 if len({v % 5 for v in p}) == 5]; assert len(P25) == 255 and len(T) == 250
def over(s): return sum(1 << k for k, p in enumerate(T) if p & s)
part = [[frozenset(i + 5*k for k in range(5) if m >> k & 1) for m in range(31)] for i in range(5)]     # a whole class modulo 5 is a progression
M = [[(s, over(s)) for s in part[i]] for i in range(5)]
def sets(size, empty):
    """All subsets of Z_25 without progressions with the given size, in which exactly the classes "empty" modulo 5 have no element."""
    ch = [[x for x in M[i] if bool(x[0]) != (i in empty)] for i in range(5)]; out = []
    for q in itertools.product(*ch[:4]):
        k = size - sum(len(x[0]) for x in q)
        if not (0 if 4 in empty else 1) <= k <= 4: continue
        m = q[0][1] & q[1][1] & q[2][1] & q[3][1]
        out += [frozenset().union(*(x[0] for x in q), s) for s, o in ch[4] if len(s) == k and not m & o]
    return out
def orbits(S, maps):
    S = set(S); rep = []
    while S:
        s = min(S, key=sorted); o = {frozenset((u*v + 25*b) % 125 for v in s) for u, b in maps}; assert o <= S | o and s in o; S -= o; rep.append((s, len(o)))
    return rep
A0 = [frozenset(5*s for s in t) for t in sets(16, {0})]; A1 = [frozenset(1 + 5*s for s in t) for t in sets(13, set())]
assert len(A0) == 625 and len(A1) == 1500 and not sets(17, {0}) and not sets(14, set())
R0 = orbits(A0, [(u, b) for u in range(125) if u % 5 for b in range(5)]); R1 = orbits(A1, [(u, b) for u in range(1, 125, 5) for b in range(5)])
assert sum(n for _, n in R0) == 625 and sum(n for _, n in R1) == 1500
for s, _ in R0 + R1: print(','.join(map(str, sorted(s))))
