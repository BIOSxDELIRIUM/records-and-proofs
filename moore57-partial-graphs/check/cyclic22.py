"""Theorem 4: the 22 x 22 table of shifts modulo 56. Two checks: the condition on the shifts, and the whole graph."""
import os, sys
from graphs import is_potential
here = os.path.dirname(os.path.abspath(__file__)); X = [list(map(int, l.split())) for l in open(os.path.join(here, "..", "data", "cyclic22.txt"))]; t = len(X); R = range(t)
assert t == 22 and all(len(r) == t for r in X)
ok1 = all(X[0][j] == 0 for j in R) and all((X[i][j] + X[j][i]) % 56 == 0 for i in R for j in R)
ok2 = all(len({X[i][j]} | {(X[i][l] + X[l][j]) % 56 for l in R if l not in (i, j)}) == t - 1 for i in R for j in R if i != j)
adj = [set() for _ in range(t + 56 * t)]; leaf = lambda i, a: t + 56 * i + a % 56
def join(a, b): adj[a].add(b); adj[b].add(a)
for i in R:
    for a in range(56):
        join(i, leaf(i, a))
        for j in R:
            if j != i: join(leaf(i, a), leaf(j, a + X[i][j]))
ok3 = is_potential(adj, R, 57); print(f"first row zero, antisymmetric: {ok1}; shifts along paths of length <= 2 distinct: {ok2}; potential 22-subgraph for degree 57: {ok3}")
print("CYCLIC CONSTRUCTION", "PASSED" if ok1 and ok2 and ok3 else "FAILED"); sys.exit(not (ok1 and ok2 and ok3))
