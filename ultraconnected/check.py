#!/usr/bin/env python3
"""python3 check.py     exact arithmetic, standard library, about a minute

1. The three graphs of the page are ultraconnected and have three pairwise non-adjacent vertices.
2. Among all graphs with 7 vertices exactly 139 are ultraconnected: K_7, these three, and 135 others.
3. Each of the 135 is critical: certificates.json holds a partial matrix A with a positive definite completion X[k] of every
   6 x 6 principal part, and a positive definite matrix Z that vanishes at the missing edges and has <A, Z> < 0, so that A has none."""
import json, os
from fractions import Fraction as F
from itertools import combinations, permutations, product

THREE = {'P': [(0, 1), (0, 2), (0, 4), (1, 3), (1, 4), (2, 3), (5, 6)],                             # the missing edges
         'Q': [(0, 1), (0, 2), (0, 4), (1, 2), (1, 5), (2, 3), (3, 6), (4, 5)],
         'R': [(0, 1), (0, 2), (0, 5), (0, 6), (1, 2), (1, 3), (2, 4), (3, 4), (5, 6)]}
pairs = lambda n: list(combinations(range(n), 2))


def parts(near, left):
    count = 0
    while left:
        count += 1; reach = left & -left
        while True:
            more = reach
            for v in range(7):
                if reach >> v & 1: more |= near[v] & left
            if more == reach: break
            reach = more
        left &= ~reach
    return count


def ultraconnected(n, edges):
    near = [0] * n
    for a, b in edges: near[a] |= 1 << b; near[b] |= 1 << a
    return all(parts(near, (1 << n) - 1 & ~S) - sum(1 for a, b in pairs(n) if S >> a & S >> b & 1 and not near[a] >> b & 1) <= 1 for S in range(1 << n))


def name(n, edges):
    """the same for isomorphic graphs, different for others: the least relabelling among those that respect a refined colouring"""
    near = [set() for _ in range(n)]
    for a, b in edges: near[a].add(b); near[b].add(a)
    colour = [len(x) for x in near]
    for _ in range(3):
        sign = [(colour[v], tuple(sorted(colour[w] for w in near[v]))) for v in range(n)]; order = sorted(set(sign)); colour = [order.index(s) for s in sign]
    cells = [[v for v in range(n) if colour[v] == c] for c in sorted(set(colour))]; best = None
    for choice in product(*(permutations(c) for c in cells)):
        place = {v: i for i, v in enumerate(v for c in choice for v in c)}
        bits = sum(1 << (min(place[a], place[b]) * n + max(place[a], place[b])) for a, b in edges)
        if best is None or bits < best: best = bits
    return n, best


def positive_definite(M):
    A = [[F(x) for x in row] for row in M]
    for k in range(len(A)):
        if A[k][k] <= 0: return False
        for i in range(k + 1, len(A)):
            q = A[i][k] / A[k][k]; A[i] = [x - q * y for x, y in zip(A[i], A[k])]
    return True


def critical(c):
    A, Z, E = c['A'], c['Z'], {tuple(sorted(e)) for e in c['edges']}; known = lambda i, j: i == j or (min(i, j), max(i, j)) in E; R = range(7)
    assert all(A[i][j] == A[j][i] and Z[i][j] == Z[j][i] and (known(i, j) or Z[i][j] == 0) for i in R for j in R)
    assert positive_definite(Z) and sum(A[i][j] * Z[i][j] for i in R for j in R if known(i, j)) < 0
    for k in R:
        X, rest = c['X'][k], [v for v in R if v != k]
        assert all(X[a][b] == X[b][a] and (not known(i, j) or X[a][b] == A[i][j]) for a, i in enumerate(rest) for b, j in enumerate(rest)) and positive_definite(X)


def main():
    three = {}
    for g, missing in THREE.items():
        edges = [e for e in pairs(7) if e not in missing]; three[g] = name(7, edges)
        assert ultraconnected(7, edges) and any(all(e in missing for e in combinations(t, 2)) for t in combinations(range(7), 3))
    path = [(0, 1), (1, 2), (2, 3), (3, 4)]; assert three['P'] == name(7, path + [(v, w) for v in range(5) for w in (5, 6)]); print('three graphs with', *(21 - len(m) for m in THREE.values()), 'edges are ultraconnected; the first is two isolated vertices joined to a path of five')
    graphs = {name(1, []): []}
    for n in range(2, 8):
        graphs = {name(n, e): e for old in graphs.values() for S in range(1 << (n - 1)) for e in [old + [(v, n - 1) for v in range(n - 1) if S >> v & 1]]}
        good = {k for k, e in graphs.items() if ultraconnected(n, e)}; print(f'{n} vertices: {len(graphs)} graphs, {len(good)} ultraconnected')
    C = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'certificates.json')))
    for c in C: critical(c)
    sure = {name(7, [tuple(sorted(e)) for e in c['edges']]) for c in C}; print(len(sure), 'graphs with 7 vertices are critical by their certificates')
    assert len(graphs) == 1044 and len(good) == 139 and len(sure) == len(C) == 135 and sure | set(three.values()) | {name(7, pairs(7))} == good and len(set(three.values())) == 3
    print('ALL CHECKS PASSED')


if __name__ == '__main__': main()
