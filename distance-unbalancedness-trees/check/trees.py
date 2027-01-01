"""Distance-unbalancedness of all trees with 5 to N vertices (default 16), from the definition. Standard library only.

For every tree: the identity (1), Lemma 2 and the inequality U >= U_3 >= L + H for trees that are not stars. For every n: the two smallest values,
compared with the table of Miklavic and Sparl, and the trees that attain them.
"""
import sys
def code(adj):                                                              # canonical string of a tree, rooted at its centre
    d = [len(a) for a in adj]; layer = [v for v in range(len(adj)) if d[v] <= 1]; rest = len(adj)
    while rest > 2:
        rest -= len(layer); new = []
        for v in layer:
            for w in adj[v]:
                d[w] -= 1
                if d[w] == 1: new.append(w)
        layer = new
    def s(v, p): return "(" + "".join(sorted(s(w, v) for w in adj[v] if w != p)) + ")"
    return min(s(c, -1) for c in layer)
def grow(trees):
    new = {}
    for adj in trees.values():
        for v in range(len(adj)):
            b = [a[:] for a in adj]; b[v].append(len(adj)); b.append([v]); new.setdefault(code(b), b)
    return new
def unbalancedness(adj):
    """list u with u[j] = part of the sum that belongs to the pairs at distance j"""
    n = len(adj); D = []
    for s in range(n):
        d = [-1] * n; d[s] = 0; q = [s]
        for v in q:
            for w in adj[v]:
                if d[w] < 0: d[w] = d[v] + 1; q.append(w)
        D.append(d)
    u = [0] * n
    for x in range(n):
        for y in range(x): u[D[x][y]] += abs(sum((a < b) - (a > b) for a, b in zip(D[x], D[y])))
    return u
def check_proof(adj, U3):
    """identity (1) and Lemma 2 for the tree, rooted at every centroid"""
    n = len(adj); b, e = (n - 2) // 2, n % 2; L, H, h = (n - 1) * (n - 2), 2 * b * (b - 1 + e), n - 2; found = 0
    for c in range(n):
        parent = [-1] * n; order = [c]; parent[c] = c
        for v in order:
            for w in adj[v]:
                if parent[w] < 0: parent[w] = v; order.append(w)
        s = [1] * n
        for v in reversed(order[1:]): s[parent[v]] += s[v]
        kids = [[w for w in adj[v] if w != parent[v]] for v in range(n)]; top = kids[c]
        if any(2 * s[v] > n for v in top): continue
        found += 1; q = len(top); a = [s[v] - 1 for v in top]; A = sum(a); dif = lambda v: sum(abs(s[x] - s[y]) for i, x in enumerate(kids[v]) for y in kids[v][:i])
        F = dif(c) + sum(x * (2 * h - 2 - 3 * x) for x in a); deep = [v for v in order if v != c and parent[v] != c]
        R = sum(dif(v) for v in order if v != c) + sum(3 * (s[v] - 1) * (s[parent[v]] - s[v] - 1) + (len(kids[parent[v]]) - 1) * len(kids[v]) * (n - 2 * s[v]) for v in deep)
        assert U3 - L == F + (q - 2) * sum(len(kids[v]) * (n - 2 * s[v]) for v in top) + R and R >= 0 and A == n - 1 - q and max(a) <= b
        if 0 < A < b: assert F + (b - A) * (q - 2) > H
        if A >= b: assert F >= H and (F == H) == (sorted(a)[-2:] == [b, b] and q == 2 if e else (sorted(a) == [b - 1, b] or sorted(a) == [0] * (q - 1) + [b]))
    assert found
def double_star(n):
    b, e = (n - 2) // 2, n % 2; edges = [(0, 1)] if e == 0 else [(0, n - 1), (1, n - 1)]; edges += [(i % 2, 2 + i) for i in range(2 * b)]; adj = [[] for _ in range(n)]
    for x, y in edges: adj[x].append(y); adj[y].append(x)
    return adj
TABLE = {5: (12, 14), 6: (20, 24), 7: (30, 38), 8: (42, 54), 9: (56, 74), 10: (72, 96), 11: (90, 122), 12: (110, 150), 13: (132, 182), 14: (156, 216), 15: (182, 254)}
N = int(sys.argv[1]) if len(sys.argv) > 1 else 16; trees = {code([[]]): [[]]}
for n in range(2, N + 1):
    trees = grow(trees)
    if n < 5: continue
    b, e = (n - 2) // 2, n % 2; L, H = (n - 1) * (n - 2), 2 * b * (b - 1 + e); values = {}; assert L + H == -(-3 * (n - 2) ** 2 // 2)
    for name, adj in trees.items():
        u = unbalancedness(adj); U3 = sum(u[:4]); check_proof(adj, U3); values.setdefault(sum(u), []).append(name); star = max(map(len, adj)) == n - 1
        assert star or (sum(u) >= U3 >= L + H and (sum(u[:5]) == L + H) == (name == code(double_star(n))))
    low = sorted(values)[:2]; assert low == [L, L + H] and (n not in TABLE or tuple(low) == TABLE[n]) and values[L + H] == [code(double_star(n))] and len(values[L]) == 1
    print(f"{n} vertices, {len(trees)} trees: smallest {low[0]} (star), second smallest {low[1]}, only for two equal stars", flush=True)
print("TREES PASSED")
