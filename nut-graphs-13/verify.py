#!/usr/bin/env python3
"""python3 verify.py     exact fractions, standard library, about ten seconds

For each of the 13 graphs of graphs.json (18, 20, ..., 42 vertices): simple, every vertex has 13 neighbours, the adjacency matrix has
a kernel of dimension 1, and no entry of the kernel vector is 0. As a test of the step from n to n + 26 it is carried out once for each."""
import json, os
from fractions import Fraction as F


def kernel(near):
    """all of it, by elimination: a list of vectors"""
    n = len(near); rows = [[F(int(j in near[i])) for j in range(n)] for i in range(n)]; pivots = []
    for c in range(n):
        p = next((r for r in range(len(pivots), n) if rows[r][c]), None)
        if p is None: continue
        k = len(pivots); rows[k], rows[p] = rows[p], rows[k]; q = rows[k][c]; rows[k] = [x / q for x in rows[k]]
        for r in range(n):
            if r != k and rows[r][c]: q = rows[r][c]; rows[r] = [x - q * y if y else x for x, y in zip(rows[r], rows[k])]
        pivots.append(c)
    return [[F(1) if i == f else -rows[pivots.index(i)][f] if i in pivots else F(0) for i in range(n)] for f in range(n) if f not in pivots]


def nut(near):
    n = len(near); assert all(len(s) == 13 and i not in s and all(i in near[j] for j in s) for i, s in enumerate(near))
    K = kernel(near); assert len(K) == 1 and all(K[0]); return K[0]


def longer(near):
    """the step from n to n + 26 at the last vertex"""
    n = len(near); v = n - 1; u = sorted(near[v]); new = [set(s) for s in near] + [set() for _ in range(26)]
    def join(a, b): new[a].add(b); new[b].add(a)
    for i, a in enumerate(u):
        new[a].remove(v); new[v].remove(a); join(a, n + i); join(v, n + 13 + i)
        for j in range(13):
            if i != j: join(n + i, n + 13 + j)
    return new


T = {int(n): w for n, w in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'graphs.json'))).items()}
assert sorted(T) == list(range(18, 43, 2))
for n, w in sorted(T.items()):
    near = [set() for _ in range(n)]
    for a, b in w['edges']: near[a].add(b); near[b].add(a)
    x = nut(near); assert len({F(a) / b for a, b in zip(w['kernel'], x)}) == 1
    nut(longer(near)); print(f'{n} and {n + 26} vertices: 13-regular nut graphs')
print('ALL CHECKS PASSED')
