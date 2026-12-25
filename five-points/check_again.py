#!/usr/bin/env python3
"""Second check, written separately from check.py: exact fractions, standard library only. Prints one line per statement.
usage: python3 check_again.py"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product

A = {(0, 1): 15, (0, 2): 5, (1, 2): 12, (0, 3): 12, (1, 3): 9, (2, 3): 19, (0, 4): 9, (1, 4): 19, (2, 4): 15, (3, 4): 5}      # squared distances
B = {(0, 1): 15, (0, 2): 5, (1, 2): 12, (0, 3): 12, (1, 3): 9, (2, 3): 19, (0, 4): 19, (1, 4): 5, (2, 4): 9, (3, 4): 15}
d = lambda m, i, j: 0 if i == j else m[min(i, j), max(i, j)]

def det(M):
    M = [list(map(Q, r)) for r in M]; out = Q(1)
    for i in range(len(M)):
        p = next((r for r in range(i, len(M)) if M[r][i]), None)
        if p is None: return Q(0)
        if p != i: M[i], M[p] = M[p], M[i]; out = -out
        out *= M[i][i]
        for r in range(i + 1, len(M)):
            f = M[r][i] / M[i][i]; M[r] = [x - f * y for x, y in zip(M[r], M[i])]
    return out

def dimension(m, n=5):
    """Dimension of the space spanned by points with these squared distances, or None if no such points exist."""
    G = [[Q(d(m, 0, i) + d(m, 0, j) - d(m, i, j), 2) for j in range(1, n)] for i in range(1, n)]; best = 0
    for k in range(1, n):
        for s in combinations(range(n - 1), k):
            v = det([[G[i][j] for j in s] for i in s])
            if v < 0: return None
            if v > 0: best = k
    return best

def cards(m, k, n=5):                                              # the k-point pieces, each up to renaming its points
    return Counter(min(tuple(d(m, p[i], p[j]) for i, j in combinations(range(k), 2)) for p in permutations(s)) for s in combinations(range(n), k))

def say(text, ok): print(("yes  " if ok else "NO   ") + text); assert ok

say("both sets exist in three-dimensional space and need all three dimensions", dimension(A) == dimension(B) == 3)
say("the ten distances agree, five lengths used twice each", cards(A, 2) == cards(B, 2) and sorted(cards(A, 2).values()) == [2] * 5)
say("the ten triangles agree", cards(A, 3) == cards(B, 3))
say("every three of the five lengths form exactly one triangle", len(cards(A, 3)) == 10)
say("the four-point pieces do not agree, so the sets are not congruent", cards(A, 4) != cards(B, 4))
say("the lists of distances from each point agree as well", Counter(tuple(sorted(d(A, i, j) for j in range(5))) for i in range(5)) == Counter(tuple(sorted(d(B, i, j) for j in range(5))) for i in range(5)))
def around(m):                                                     # for each point, the triangles seen from it: two distances to it and the third side
    return Counter(tuple(sorted((min(d(m, i, a), d(m, i, b)), max(d(m, i, a), d(m, i, b)), d(m, a, b)) for a, b in combinations([j for j in range(5) if j != i], 2))) for i in range(5))
say("the triangles sorted by the point they are seen from do not agree, so such descriptions tell A and B apart", around(A) != around(B))

E4 = list(combinations(range(4), 2)); seen = {}
for w in product(range(6), repeat=6):                              # every way to give six lengths to the six pairs of four points
    m = dict(zip(E4, w)); deck = tuple(sorted(cards(m, 3, 4).items())); seen.setdefault(deck, set()).add(next(iter(cards(m, 4, 4))))
say("four points are always determined by their triangles, in any metric space", all(len(v) == 1 for v in seen.values()))

E5 = list(combinations(range(5), 2)); matchings = [p for p in combinations(E5, 2) if not set(p[0]) & set(p[1])]
def factor(rest):                                                  # the ways to split the ten pairs into five disjoint couples
    if not rest: yield (); return
    for m in matchings:
        if rest[0] in m and set(m) <= set(rest):
            for f in factor([e for e in rest if e not in m]): yield (m,) + f
F = list(factor(E5)); six = {min(tuple(sorted((tuple(sorted((p[a], p[b]))), c) for (a, b), c in m)) for p in permutations(range(5)))
     for f in F for q in permutations(range(5)) for m in [[(e, q[i]) for i, x in enumerate(f) for e in x]]} if len(F) == 6 else set()
say("there are six ways to split the pairs of five points into five disjoint couples, and six different bodies for any five lengths", len(six) == 6)
say("each of the six has every three lengths as exactly one triangle", all(len({tuple(sorted(dict(s)[e] for e in combinations(t, 2))) for t in combinations(range(5), 3)}) == 10 for s in six))
print("ALL CHECKS PASSED")
