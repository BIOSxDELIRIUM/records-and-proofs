"""Theorem 3 for q = 31, U = {1, 2, 4, 8, 16}: a potential 31-subgraph for degree 56, built from the definition and checked as a whole.
The same is done for q = 7, U = {1, 2, 4}, which gives a potential 7-subgraph for degree 10."""
import sys
from graphs import is_potential
def build(q, U):
    inv = lambda a: pow(a, q - 2, q); leaves = [("point", s, b) for s in range(q) for b in range(1, q)] + [("line", s, a) for s in range(q) for a in range(1, q) if a not in U]
    ix = {l: q + i for i, l in enumerate(leaves)}; adj = [set() for _ in range(q + len(leaves))]
    def join(a, b): adj[a].add(b); adj[b].add(a)
    for l in leaves: join(l[1], ix[l])
    for kind, s, b in leaves:
        if kind == "point":
            for s2 in range(q):
                if s2 != s:
                    a = inv(b * (s - s2) % q); join(ix["point", s, b], ix["point", s2, -b % q] if a in U else ix["line", s2, a])
    return adj
ok = True
for q, U in ((7, {1, 2, 4}), (31, {1, 2, 4, 8, 16})):
    sums = [(pow(u, q - 2, q) + pow(w, q - 2, q)) % q for u in U for w in U if u <= w]; cond = all(2 * u % q in U for u in U) and len(set(sums)) == len(sums)
    k = 2 * q - 1 - len(U); good = is_potential(build(q, U), range(q), k); ok &= cond and good
    print(f"q = {q}, U = {sorted(U)}: conditions on U {cond}, potential {q}-subgraph for degree {k}: {good}, bound of Proposition 2: {(k + 3) // 2}")
print("THIRTY-ONE BRANCHES", "PASSED" if ok else "FAILED"); sys.exit(not ok)
