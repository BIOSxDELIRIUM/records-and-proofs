#!/usr/bin/env python3
"""Two non-congruent 5-point sets in R^3 with the same 10 triangles; 4 points are never enough. Exact integers only, standard library.
usage: python3 check.py"""
import itertools as I
from collections import Counter, defaultdict
PAIRS = [(i, j) for j in range(1, 5) for i in range(j)]
SQ = [15, 5, 12, 9, 19]                       # squared lengths, each used twice
A, B = "0122343401", "0122344130"            # which length sits on (01)(02)(12)(03)(13)(23)(04)(14)(24)(34)

def matrix(word, sq=SQ):
    M = [[0] * 5 for _ in range(5)]
    for (i, j), c in zip(PAIRS, word): M[i][j] = M[j][i] = sq[int(c)]
    return M
def det(M):
    return 1 if not M else sum((-1) ** j * M[0][j] * det([r[:j] + r[j + 1:] for r in M[1:]]) for j in range(len(M)))
def rank3_psd(M):                             # doubled Gram matrix at point 0: PSD of rank exactly 3 <=> spans R^3
    G = [[M[0][i] + M[0][j] - M[i][j] for j in range(1, 5)] for i in range(1, 5)]
    m = {S: det([[G[i][j] for j in S] for i in S]) for r in range(1, 5) for S in I.combinations(range(4), r)}
    return all(v >= 0 for v in m.values()) and m[(0, 1, 2, 3)] == 0 and any(v > 0 for S, v in m.items() if len(S) == 3)
def triangles(M):
    return Counter(tuple(sorted((M[a][b], M[a][c], M[b][c]))) for a, b, c in I.combinations(range(5), 3))
def congruent(M, N):
    return any(all(M[i][j] == N[p[i]][p[j]] for i, j in PAIRS) for p in I.permutations(range(5)))
def four_points_ambiguous():                  # every labelling of the 6 edges of K4 by at most 6 lengths
    E = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3)]; ix = {e: k for k, e in enumerate(E)}
    P = [[ix[tuple(sorted((p[a], p[b])))] for a, b in E] for p in I.permutations(range(4))]
    T = [(0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 4, 5)]; g = defaultdict(set)
    for c in I.product(range(6), repeat=6):
        g[tuple(sorted(tuple(sorted(c[i] for i in t)) for t in T))].add(min(tuple(c[i] for i in p) for p in P))
    return sum(len(v) > 1 for v in g.values())

if __name__ == "__main__":
    a, b = matrix(A), matrix(B)
    r = {"A lies in R^3": rank3_psd(a), "B lies in R^3": rank3_psd(b), "same triangles": triangles(a) == triangles(b),
         "not congruent": not congruent(a, b), "four points never ambiguous": four_points_ambiguous() == 0,
         "control: spoiled length is rejected": not rank3_psd(matrix(A, [15, 5, 12, 9, 18]))}
    for k, v in r.items(): print("OK  " if v else "FAIL", k)
    print(sorted(triangles(a).items()))
    raise SystemExit(not all(r.values()))
