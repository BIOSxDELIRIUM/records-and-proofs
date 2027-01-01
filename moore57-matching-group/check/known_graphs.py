"""Lemma 1, the matching groups and the equations of Section 5 at every vertex of the Petersen and Hoffman-Singleton graphs."""
from itertools import combinations

def petersen():
    pairs = list(combinations(range(5), 2))
    return [{j for j, q in enumerate(pairs) if not set(p) & set(q)} for p in pairs]
def hoffman_singleton():
    """five pentagons (0, a, y), five pentagrams (1, b, z), and (0, a, y) ~ (1, b, a*b + y)"""
    v = [(s, a, y) for s in (0, 1) for a in range(5) for y in range(5)]; number = {x: i for i, x in enumerate(v)}
    adj = [set() for _ in v]
    for s, a, y in v:
        for step in ((1, 4) if s == 0 else (2, 3)): adj[number[s, a, y]].add(number[s, a, (y + step) % 5])
        if s == 0:
            for b in range(5): i, j = number[0, a, y], number[1, b, (a * b + y) % 5]; adj[i].add(j); adj[j].add(i)
    return adj
def closure(gens, n):
    seen = {tuple(range(n))}; group = list(seen)
    for g in group:
        for s in gens:
            h = tuple(s[x] for x in g)
            if h not in seen: seen.add(h); group.append(h)
    return group

for name, adj, k, order in (("Petersen", petersen(), 3, 2), ("Hoffman-Singleton", hoffman_singleton(), 7, 720)):
    n = k - 1; size = len(adj); assert size == k * k + 1 and all(len(a) == k for a in adj)
    assert all(len(adj[x] & adj[y]) == (0 if y in adj[x] else 1) for x, y in combinations(range(size), 2))
    equations = 0
    for r in range(size):
        branches = sorted(adj[r]); leaves = [sorted(adj[i] - {r}) for i in branches]; place = {x: (i, a) for i, O in enumerate(leaves) for a, x in enumerate(O)}
        def match(i, j): return [next(place[y][1] for y in adj[x] if y in place and place[y][0] == j) for x in leaves[i]]
        m = {(i, j): match(i, j) for i in range(k) for j in range(k) if i != j}; m.update({(0, 0): list(range(n))})
        # names of the points: leaf a of branch 0 and the leaf of branch i to which it is matched
        back = {i: [m[0, i].index(x) for x in range(n)] for i in range(k)}
        s = {(i, j): tuple(back[j][m[i, j][m[0, i][a]]] for a in range(n)) for i, j in m if i != j}
        assert all(s[0, j] == tuple(range(n)) for j in range(1, k))
        for i, j in s:                                                    # Lemma 1
            D = [s[i, j]] + [tuple(s[l, j][x] for x in s[i, l]) for l in range(k) if l not in (i, j)]
            assert len(D) == n and all(len({d[x] for d in D}) == n for x in range(n))
        assert len(closure(sorted(set(s.values())), n)) == order
        for t in range(1, k):                                             # X^2 + X + B B^T - n I and Y B^T + B^T (I + X) are constant on pairs of branches
            inside = [x for O in leaves[:t] for x in O]; outside = [x for O in leaves[t:] for x in O]; I, U = set(inside), set(outside)
            for first, second in ((inside, inside), (outside, inside)):
                value = {}
                for x in first:
                    for y in second:
                        if first is inside: f = len(adj[x] & adj[y] & I) + (y in adj[x]) + len(adj[x] & adj[y] & U) - n * (x == y)
                        else: f = len(adj[x] & U & adj[y]) + (y in adj[x]) + len(adj[x] & I & adj[y])
                        assert value.setdefault((place[x][0], place[y][0]), f) == f
                equations += 1
    print(f"{name} graph: degree {k}, {size} vertices, Lemma 1 holds and the matching group has order {order} at every vertex, {equations} block equations")
print("KNOWN GRAPHS PASSED")
