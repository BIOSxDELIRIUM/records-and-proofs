"""Four points are determined by their triangles. Only which distances are equal matters, so six values suffice."""
import itertools
E = list(itertools.combinations(range(4), 2))
P = list(itertools.permutations(range(4)))
def triangles(d): return tuple(sorted(tuple(sorted(d[E.index(e)] for e in itertools.combinations(t, 2))) for t in itertools.combinations(range(4), 3)))
def shape(d): return min(tuple(d[E.index(tuple(sorted((p[a], p[b]))))] for a, b in E) for p in P)
found = {}
for d in itertools.product(range(6), repeat=6): found.setdefault(triangles(d), set()).add(shape(d))
two = sum(len(v) > 1 for v in found.values())
print(len(found), "sets of triangles,", two, "of them shared by two different shapes")
raise SystemExit(1 if two else 0)
