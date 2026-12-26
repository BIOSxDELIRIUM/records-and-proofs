#!/usr/bin/env python3
"""python3 verify.py     a few seconds, standard library

blocks.json: row i of a block is [colour of vertex i, colours of the edges from i to i+1, ..., i+k]. The rows are read cyclically.
Checked from the definition of a total colouring: every block alone, every ordered pair of blocks, every exceptional order;
that the lengths of the blocks add up to exactly the orders n >= 2k+1 that are not exceptional; and the count behind the lower bound."""
import json, os
from itertools import product


def total_colouring(rows, k, colours):
    n = len(rows); seen = [set() for _ in range(n)]; assert n >= 2 * k + 1 and all(len(r) == k + 1 and all(0 <= c < colours for c in r) for r in rows)
    for i, r in enumerate(rows):
        for place, c in [(i, r[0])] + [(j % n, r[d]) for d in range(1, k + 1) for j in (i, i + d)]:
            assert c not in seen[place], (n, place, c); seen[place].add(c)                       # the vertex and its edges
        assert all(rows[(i + d) % n][0] != r[0] for d in range(1, k + 1))                        # neighbours


for k, w in ((int(k), w) for k, w in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'blocks.json'))).items()):
    C = 2 * k + 1; B = {int(n): t for n, t in w['blocks'].items()}; X = {int(n): t for n, t in w['exceptions'].items()}
    assert all(len(t) == n for t in (B, X) for n, t in t.items()) and sorted(X) == list(range(C + 2, 3 * (k + 1), 2))
    for t in B.values(): total_colouring(t, k, C)
    for s, t in product(B.values(), repeat=2): total_colouring(s + t, k, C)
    for t in X.values(): total_colouring(t, k, C + 1)
    sums = {0}
    for n in range(1, 6 * C): sums |= {n} if any(n - b in sums for b in B) else set()
    assert [n for n in range(C, 6 * C) if n not in sums] == sorted(X) and C in B                 # five more C in a row: then all larger ones
    assert all(C * max(s + (n - s) // 2 for s in range(3)) < n * (k + 1) for n in X)
    print(f'k = {k}: {len(B)} blocks, {len(B) ** 2} pairs, {len(X)} exceptional orders {sorted(X)}')
print('ALL CHECKS PASSED')
