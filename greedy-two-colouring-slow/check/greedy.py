"""The greedy recolouring algorithm on the graphs of Theorem 2 and on the construction of Section 3. Standard library only.

A step recolours a vertex with the largest gain (neighbours of its own colour minus neighbours of the other colour), as long as this gain is positive.
Ties are broken at random, or in favour of the first or the last vertex.
"""
import random, sys, time
def groups(k):
    """the graph of Theorem 2: groups (name, size, colour) and complete joins between groups; q = r = k odd, d = 2k"""
    q, r, d = k, k, 2 * k; G = {}; J = []
    for j in range(q): G["W", j] = (d, 0)
    for i in range(1, r + 1):
        c = i % 2
        for j in range(q): G["C", i, j] = (2, c); J.append((("C", i, j), ("W", j)))
        if i < r:
            G["U", i] = (1, 1 - c); G["V", i] = (d + 1, c); J.append((("U", i), ("V", i)))
            for j in range(q): J.append((("C", i, j), ("U", i)))
        if i > 1:
            for j in range(q): J.append((("V", i - 1), ("C", i, j)))
    u = sum(s for s, c in G.values()); bias = {}
    for g in G:
        if g[0] == "C": bias[g] = d + 3 if g[1] == 1 < r else d + 2 if r == 1 else 1 if g[1] == r else 2
        if g[0] == "U": bias[g] = 2
        if g[0] == "V": bias[g] = 2 * q
    return G, J, bias, u
def graph(k):
    """explicit graph: adjacency lists and the colouring"""
    G, J, bias, u = groups(k); where = {}; colour = []
    for g, (s, c) in G.items(): where[g] = range(len(colour), len(colour) + s); colour += [c] * s
    assert len(colour) == u == 6 * k * k - 2; F = [range(u, 2 * u + 1), range(2 * u + 1, 3 * u + 2)]; colour += [0] * (u + 1) + [1] * (u + 1); adj = [[] for _ in colour]
    def join(A, B):
        for a in A:
            for b in B: adj[a].append(b); adj[b].append(a)
    for a, b in J: join(where[a], where[b])
    for g, b in bias.items(): assert 0 < b <= u + 1; join(where[g], F[G[g][1]][:b])
    join(F[0], F[1]); return adj, colour
def one_colour(adj, colour):
    """Section 3: 35n vertices, all of them have colour 0 at the start"""
    n = len(colour); S = [v for v in range(n) if colour[v]]; A = [list(x) for x in adj] + [[] for _ in range(34 * n)]; P = range(n, 21 * n); Q = range(21 * n, 31 * n); R = range(31 * n, 35 * n)
    def join(X, Y):
        for a in X:
            for b in Y: A[a].append(b); A[b].append(a)
    join(P, Q); join(R, S); join(R, P[:3 * n]); join(S, P[3 * n:7 * n]); return A, [0] * (35 * n), len(S)
def run(adj, colour, rule, seed=0):
    """greedy run with buckets; returns the number of steps and the set of gains that occurred"""
    rng = random.Random(seed); c = list(colour); n = len(c); gain = [sum(1 if c[w] == c[v] else -1 for w in adj[v]) for v in range(n)]; where = {}
    for v in range(n): where.setdefault(gain[v], set()).add(v)
    steps = 0; seen = set()
    while True:
        g = max(x for x in where if where[x])
        if g <= 0: return steps, seen
        B = where[g]; v = min(B) if rule == "first" else max(B) if rule == "last" else rng.choice(sorted(B)); seen.add(g)
        for w in adj[v]:
            where[gain[w]].discard(w); gain[w] += -2 if c[w] == c[v] else 2; where.setdefault(gain[w], set()).add(w)
        where[g].discard(v); c[v] ^= 1; gain[v] = -g; where.setdefault(-g, set()).add(v); steps += 1
if __name__ == "__main__":
    t = time.time()
    for k in (1, 3, 5) + ((7, 9) if len(sys.argv) > 1 else ()):
        adj, colour = graph(k); n = len(colour); L = 2 * k ** 3 + 4 * k * k - 2; assert n == 18 * k * k - 4 and all(len(set(a)) == len(a) and v not in a for v, a in enumerate(adj)) and 39 * 39 * L * L > n ** 3
        for rule, seed in (("first", 0), ("last", 0)) + tuple(("random", s) for s in range(6)): s, g = run(adj, colour, rule, seed); assert s == L and g <= {1, 2}, (k, rule, s, L)
        print(f"k = {k}: {n} vertices, every run has {L} steps ({time.time() - t:.1f} s)", flush=True)
    adj, colour = graph(1); A, zero, s1 = one_colour(adj, colour); n = len(colour)
    for rule, seed in (("first", 0), ("last", 0), ("random", 1), ("random", 2)): s, _ = run(A, zero, rule, seed); assert s == 14 * n + s1 + 4, s
    print(f"one colour at the start: {len(zero)} vertices, {14 * n + s1 + 4} steps in every run ({time.time() - t:.1f} s)"); print("GREEDY PASSED")
