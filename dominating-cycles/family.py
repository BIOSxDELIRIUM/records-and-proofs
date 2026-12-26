#!/usr/bin/env python3
"""python3 family.py     the graphs with 4q + 2 vertices, q = 4, ..., 8: all perfect dominating sets with at most 4 vertices, from the definition"""
from itertools import combinations

for q in range(4, 9):
    n = 4 * q + 2; near = [{(i + d) % n for d in range(1, n, 4)} for i in range(n)]
    assert all(i in near[j] for i in range(n) for j in near[i])
    least = [set(D) for k in range(1, 5) for D in combinations(range(n), k) if all(len(near[v] & set(D)) == 1 for v in range(n) if v not in D)]
    assert len(least) == n and all({(i + j) % n for j in range(4)} in least for i in range(n))       # exactly the runs of four
    links = [[b for b in range(n) if len(least[a] & least[b]) == 3] for a in range(n)]; seen = [0]
    for a in seen: seen += [b for b in links[a] if b not in seen]
    assert len(seen) == n and all(len(x) == 2 for x in links); print(f'q = {q}: the minimum perfect dominating sets of a graph with {n} vertices form a cycle of length {n}')
print('ALL CHECKS PASSED')
