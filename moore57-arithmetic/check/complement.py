"""Theorem 5 (a), local condition: the homomorphism f : M -> Z on the lattice of the graph P.

P has 1346 vertices: root 0, neighbours 1..57, leaves of 23 branches. The lattice M of Step 1 has generators e_i, a_i, j. Its radical has rank
24 + 24 (the nullities of the two matrices, see whole_graph_conditions.py). The program checks that the 48 relations of the proof
lie in the radical, that they are independent, and that f (the formal new leaf of a missing branch) vanishes on all of them
with f(e_i) = 0 and f(j) = 1."""
import os, sys
from fractions import Fraction as F
here = os.path.dirname(os.path.abspath(__file__))
L = open(os.path.join(here, "..", "data", "partial23_matchings.txt")).read().split("\n"); t = int(L[0]); m = 58 + 56 * t
N = [set() for _ in range(m)]
def edge(a, b): N[a].add(b); N[b].add(a)
for b in range(57): edge(0, 1 + b)
for b in range(t):
    for i in range(56): edge(1 + b, 58 + 56 * b + i)
for l in L[1:]:
    v = list(map(int, l.split()))
    if v:
        for i, p in enumerate(v[2:]): edge(58 + 56 * v[0] + i, 58 + 56 * v[1] + p)
n = 2 * m + 1                                                   # generators e_0.., a_0.., j
def form(u, v):
    if u > v: u, v = v, u
    if v == 2 * m: return 3250 if u == 2 * m else 1 if u < m else 57
    if v < m: return int(u == v)
    if u < m: return int(v - m in N[u])
    return 56 * (u == v) + 1 - int(v - m in N[u - m])
rel = []
for v in range(1 + t):                                          # root and the first t branches: all neighbours lie in P
    r = {m + v: 1}; q = {v: 56, 2 * m: 1, m + v: -1}
    for u in N[v]: r[u] = -1; q[m + u] = -1
    rel += [r, q]
bad = sum(1 for r in rel for g in range(n) if sum(c * form(k, g) for k, c in r.items()))
rows, rank = [{k: F(c) for k, c in r.items()} for r in rel], 0
while rows:
    r = {k: c for k, c in rows.pop().items() if c}
    if not r: continue
    k = next(iter(r)); rank += 1
    rows = [{x: s.get(x, 0) - s[k] / r[k] * r.get(x, 0) for x in set(s) | set(r)} if s.get(k) else s for s in rows]
f = [0] * n; f[2 * m] = 1; f[m + 1 + t] = 1                       # j, one missing branch, one leaf in every given branch
for b in range(t): f[m + 58 + 56 * b + 7 * b % 56] = 1
on_rel = {sum(c * f[k] for k, c in r.items()) for r in rel}
ok = m == 1346 and not bad and rank == 48 and on_rel == {0} and not any(f[:m]) and f[2 * m] == 1
print(f"{len(rel)} relations, products with generators that are not zero: {bad}, rank {rank}, values of f on them: {sorted(on_rel)}")
print("COMPLEMENT CHECK", "PASSED" if ok else "FAILED"); sys.exit(not ok)
