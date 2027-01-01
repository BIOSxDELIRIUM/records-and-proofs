"""The finite part of the proof of Theorem 1 (sizes 4 to 27) and a test of the inequalities used for larger sizes. Exact arithmetic.

F(n) = n + 6 f(n), where the file with f(0), ..., f(27) is written by check/spanning.cpp (first argument). For n = h + u in (h, 3h], h = 3 or 9, suppose a set of n points that spans
more than the smallest dimension has at least f(n-1) + 1 lines, so T >= F(n-1) + 7. Let a = n - t be the largest number of points in a hyperplane.
For every t the smaller of the two bounds for T is at most F(n-1) + 1, a contradiction.
"""
import sys
from fractions import Fraction as Q
f = [int(l.split()[1]) for l in open(sys.argv[1])]; F = [n + 6 * x for n, x in enumerate(f)]
def two(t, top): return max(F[b] + F[t - b] + 6 * b * (t - b) for b in range((t + 1) // 2, min(t, top) + 1))     # the two smaller levels, b >= c, b <= a
rows = []
for n in range(4, 28):
    h = 3 if n <= 9 else 9; left = []
    for t in range(1, n):
        a = n - t
        if 3 * a < n: break
        average = n * n - Q(3, 2) * n * (1 - Q(n, 9 * h)) * t                # fact (B), the space has at least 9h points
        cut = (F[a - 1] + 1 if a <= h else F[a]) + two(t, a)
        if min(average, cut) > F[n - 1] + 1: left.append(t)
    rows.append((n, left))
assert all(not l for _, l in rows), rows
print("sizes 4 to 27: no largest hyperplane section is possible")
# sizes above 27: h = 27, 81, 243, 729; bounds for t from G(u-1) >= 3(u-1)^2/2 - 1/2, every u, exact
for h in (27, 81, 243, 729):
    for u in range(1, 2 * h + 1):
        n = h + u; top = Q(4 * h * u - u * u + 6 * u - 16, 1) / (3 * n * (1 - Q(n, 9 * h))); tmax = int(top)
        assert 100 * tmax < 76 * h
        for t in range(max(1, u), tmax + 1):                                  # first case, a = h - d
            d = t - u; assert -12 * h + 18 * u + 21 * d + 4 < 0
        for t in range(2, min(tmax, u) + 1):                                  # third case, a >= 4h/3 + 1
            if n - t >= 4 * h // 3 + 1: assert 8 * h * (t - 1) - 9 * t * t - 3 * t >= 0
print("h = 27, 81, 243, 729: the bound for t and the inequalities of the first and third case hold for all sizes")
G = [max(F[b] + F[u - b] + 6 * b * (u - b) for b in range(max(0, u - 27), min(u, 27) + 1)) for u in range(55)]
assert all(G[s] + G[t] <= G[s + t - 1] + 1 for s in range(1, 10) for t in range(1, 21)); print("h = 27: G(s) + G(t) <= G(s+t-1) + 1 in the second case")
assert all(2 * G[u] >= 3 * u * u for u in range(2, 55)) and all(2 * (G[u] - G[u - 1]) <= 9 * u - 4 and G[u] <= 2 * u * u for u in range(1, 55)); print("h = 27: the inequalities (E) hold")
print("CONSTANTS PASSED")
