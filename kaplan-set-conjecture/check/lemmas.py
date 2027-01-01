"""Exact numerical tests of Lemmas 3, 5 and 6 and of the inequalities in the proof of Theorem 1, for h = 3, 9 and 27.

The proof does not depend on this program. The values of F_1, F_2 come from all subsets, F_3 from check/all_subsets.cpp (first argument),
F_4 from data/maxima.txt.
"""
import sys
from fractions import Fraction
from itertools import combinations, product

def maxima(d):
    """largest number of lines for every size in dimension d <= 2, all subsets"""
    pts = list(product(range(3), repeat=d)); lines = [set(l) for l in combinations(range(len(pts)), 3) if all(sum(pts[x][i] for x in l) % 3 == 0 for i in range(d))]
    best = [0] * (len(pts) + 1)
    for S in range(1 << len(pts)):
        s = {i for i in range(len(pts)) if S >> i & 1}; best[len(s)] = max(best[len(s)], sum(l <= s for l in lines))
    return best
f = {1: maxima(1), 2: maxima(2), 3: [int(l.split()[1]) for l in open(sys.argv[1])], 4: [int(l.split()[1]) for l in open("data/maxima.txt")]}
assert [len(f[d]) for d in (1, 2, 3, 4)] == [4, 10, 28, 82]
for d in (1, 2, 3): assert f[d] == f[d + 1][:3 ** d + 1]                   # the equality of maxima in consecutive dimensions
F = {d: [n + 6 * x for n, x in enumerate(f[d])] for d in f}; tests = 0
for k in (2, 3, 4):
    h = 3 ** (k - 1); g = F[k - 1]; top = F[k]
    G = [max(g[b] + g[u - b] + 6 * b * (u - b) for b in range(max(0, u - h), min(u, h) + 1)) for u in range(2 * h + 1)]
    assert G[0] == 0 and G[1] == 1 and all(G[u] <= 2 * u * u for u in range(2 * h + 1)) and all(2 * G[u] >= 3 * u * u for u in range(2, 2 * h + 1))
    for u in range(2 * h + 1):
        assert top[h + u] >= h * h + G[u]                                 # Lemma 3(a), and Lemma 5
        if 3 * u <= h: assert top[h + u] == h * h + G[u]
        for e in range(2 * h - u + 1):
            assert 2 * (G[u + e] - G[u]) <= 9 * u * e + 5 * e * e; tests += 1   # Lemma 3(c)
        for e in range(1, h):                                             # Lemma 3(d)
            for b in range(max(0, u + e - (h - e)), h - e + 1):
                c = u + e - b
                if h - e >= b >= c >= 0: assert 2 * (g[h - e] + g[b] + g[c] + 6 * b * c) <= 2 * (h * h + G[u]) + e * (-6 * h + 9 * u + 11 * e); tests += 1
    for a in range(-(-4 * h // 3), 3 * h):                                # Lemma 6
        for t in range(1, min(3 * h // 4, 3 * h - a) + 1): assert top[a + t] > top[a] + 2 * t * t; tests += 1
    for x in range(h, 3 * h): assert top[x + 1] - top[x] >= 1 + Fraction(3 * x * (x - h), 2 * h)
    for s in range(1, h):                                                 # third case of the proof
        for t in range(1, 3 * h // 4 + 1):
            if 3 * s < h: assert G[s + t] > G[s] + G[t]; tests += 1
print(f"Lemmas 3, 5, 6 and the third case hold for h = 3, 9, 27 ({tests} inequalities)")
bound = [(Fraction(u, 1000) * (4 - 10 * Fraction(u, 1000) + Fraction(u, 1000) ** 2)) / ((1 + Fraction(u, 1000)) * (8 - Fraction(u, 1000))) for u in range(1, 2001)]
assert max(bound) < Fraction(1, 18) and all(x < 0 for x in bound[499:])
print("LEMMAS PASSED")
