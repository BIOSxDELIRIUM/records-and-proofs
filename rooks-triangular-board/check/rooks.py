"""Rooks on a triangular board: the sets of Section 4 for n <= 400, both bounds, and a complete search for n <= 8. Standard library only."""
from itertools import combinations
def dominates(D, n):
    """every cell (x, y, z), x + y + z = n, agrees with some rook in one coordinate"""
    assert all(sum(d) == n and min(d) >= 0 for d in D); X, Y, Z = ({d[i] for d in D} for i in range(3))
    return all(y in Y or n - x - y in Z for x in range(n + 1) if x not in X for y in range(n + 1 - x))
def up(a, b): return -(-a // b)
def step(D, n): return [(n + 2, 0, 0)] + [(x, y + 1, z + 1) for x, y, z in D]                       # (a)
def triples(s):                                                                                     # (b)
    r = s // 2; T = [(t, t + r + 1, 2 * r + 2 - 2 * t) for t in range(1, r + 1)] + [(t, t - r, 4 * r + 3 - 2 * t) for t in range(r + 1, s + 1)]
    assert all(sum(t) == 3 * r + 3 for t in T) and all(sorted(t[i] for t in T) == list(range(1, s + 1)) for i in range(3)); return T
def small_values(values, n):
    """ceil(3p/2) rooks that take the p given numbers in every coordinate"""
    p = len(values); left = [(0, v) for v in values] + [(1, v) for v in values] + [(2, v) for v in values]; half = (3 * p + 1) // 2; D = []
    for i in range(half):                                                    # the i-th value and the value half a round later have different coordinates
        d = [None] * 3; c, v = left[i]; d[c] = v
        if i + half < 3 * p: c, v = left[i + half]; assert d[c] is None; d[c] = v
        free = [j for j in range(3) if d[j] is None]; rest = n - sum(x for x in d if x is not None); assert rest >= 0
        for j in free: d[j] = 0
        d[free[-1]] = rest; D.append(tuple(d))
    return D
def rooks(n):
    if n == 1: return [(0, 0, 1)]
    if n % 3 == 2: return step(rooks(n - 2), n - 2)
    if n % 3 == 1: return step(rooks(n - 2), n - 2)
    if n % 2: s = n // 3; return [tuple(2 * i - 1 for i in t) for t in triples(s)] + small_values([2 * i for i in range(up(s, 4))], n)           # (c)
    s = n // 3 + 1; return [tuple(2 * i - 2 for i in t) for t in triples(s)] + small_values([2 * i + 1 for i in range(up(s, 4) - 1)], n)        # (d)
for n in range(401):
    D = rooks(n); assert dominates(D, n) and 24 * len(D) <= 11 * n + 48, n
print("n <= 400: the sets of Section 4 attack or occupy every cell and have at most 11n/24 + 2 rooks")
SIX = [(0, 2, 4), (2, 4, 0), (4, 0, 2)]; NINETEEN = [(0, 8, 11), (1, 16, 2), (2, 12, 5), (4, 2, 13), (6, 6, 7), (8, 10, 1), (10, 0, 9), (12, 4, 3), (18, 1, 0)]
best = {}
for n, D in ((0, [(0, 0, 0)]), (1, [(0, 0, 1)]), (6, SIX), (19, NINETEEN)):
    while n <= 400:
        assert dominates(D, n)
        if n not in best or len(D) < best[n]: best[n] = len(D)
        D = step(D, n); n += 2
assert all(best[n] == n // 2 for n in range(6, 401, 2)) and all(best[n] == (n - 1) // 2 for n in range(19, 401, 2)); print("Theorem 3: n/2 rooks for even n >= 6, (n-1)/2 rooks for odd n >= 19, up to 400")
OEIS = [1, 1, 2, 2, 3, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 9, 10, 10, 11, 11]                 # A229803, n = 0, ..., 23
low = [up(3 * (n + 1), 7) for n in range(24)]; got = [min(best[n], len(rooks(n))) for n in range(24)]
assert got == OEIS and all(a <= b for a, b in zip(low, OEIS)) and [n for n in range(24) if low[n] < OEIS[n]] == [13, 15, 17, 20, 22] and all(24 * g >= 11 * n for n, g in enumerate(OEIS))
assert [n for n in range(24) if OEIS[n] < n // 2 + 1] == [6, 8, 10, 12, 14, 16, 18, 19, 20, 21, 22, 23]; print("computed values for n <= 23: attained by these sets, the lower bound is exact except for 13, 15, 17, 20, 22")
for n in range(9):
    cells = [(x, y, n - x - y) for x in range(n + 1) for y in range(n + 1 - x)]; k = OEIS[n] - 1
    assert not any(dominates(D, n) for D in combinations(cells, k)), n
print("n <= 8: complete search, one rook less is never enough"); print("ROOKS PASSED")
