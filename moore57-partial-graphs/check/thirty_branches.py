"""Theorem 1 for q = 29: the graph is built literally from the definition (vectors, functionals, lines through 0) and every property is checked."""
import sys
from graphs import is_potential
q = 29; E = [(x, y) for x in range(q) for y in range(q) if (x, y) != (0, 0)]                # non-zero vectors, also used as functionals (u, v): (x, y) -> ux + vy
D = [frozenset((c * x % q, c * y % q) for c in range(1, q)) for x, y in [(1, m) for m in range(q)] + [(0, 1)]]      # the 30 lines without 0
ix = {}
for d in range(30): ix["D", d] = len(ix)
for v in E: ix["v", v] = len(ix)
for f in E: ix["f", f] = len(ix)
adj = [set() for _ in ix]
def join(a, b): adj[ix[a]].add(ix[b]); adj[ix[b]].add(ix[a])
value = lambda f, v: (f[0] * v[0] + f[1] * v[1]) % q
for d, line in enumerate(D):
    for v in line: join(("D", d), ("v", v))
    for f in E:
        if all(value(f, v) == 0 for v in line): join(("D", d), ("f", f))
for f in E:
    for v in E:
        if value(f, v) == 1: join(("v", v), ("f", f))
ok = is_potential(adj, range(30), 57); print(f"30 branches, {len(adj)} vertices, {sum(map(len, adj)) // 2} edges, potential 30-subgraph for degree 57: {ok}")
sign = [0] * 30 + [1] * 840 + [-1] * 840                                                   # the eigenvalue -29 on the leaves, zero sum on every branch
eig = all(sum(sign[w] for w in adj[v] if w >= 30) == -29 * sign[v] for v in range(30, len(adj))); print("the leaf graph has the eigenvalue -29:", eig)
print("THIRTY BRANCHES", "PASSED" if ok and eig else "FAILED"); sys.exit(not (ok and eig))
