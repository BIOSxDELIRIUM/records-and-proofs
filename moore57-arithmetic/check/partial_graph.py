"""Exact check of the partial Moore graph on 23 branches. Python standard library only, integers of any length.

Input: data/partial23_voltages.txt, a 23 x 23 table a[g][h] of elements of G = AGL(1,8) (order 56).
Leaves are pairs (g, x) with x in G; (g, x) is joined to (h, x*a[g][h]).
The same graph is stored without the group in data/partial23_matchings.txt; equality is verified.

Checked: every two branches are joined by a perfect matching; no triangle and no 4-cycle; on functions whose sum
over every branch is zero the quadratic form of the graph lies strictly between -8 and 7.
For the last point the space of functions on G is the regular representation. All its non-trivial irreducible
constituents occur in the action on the 8 points of F_8 and in the action of G on Z_7, so two small integer
matrices decide the question; positivity is proved with fraction-free elimination (Bareiss), all leading minors > 0."""
import os, sys

here = os.path.dirname(os.path.abspath(__file__)); data = os.path.join(here, "..", "data")

def f8(a, b):                       # multiplication in F_8 = F_2[w]/(w^3+w+1)
    r = 0
    for i in range(3):
        if b >> i & 1: r ^= a << i
    for i in (4, 3):
        if r >> i & 1: r ^= 0b1011 << (i - 3)
    return r
W = [1]
for _ in range(6): W.append(f8(W[-1], 2))
els = [tuple(range(8))]; ix = {els[0]: 0}          # elements in breadth-first order from z -> z+1, z -> w*z
for p in els:
    for g in (tuple(x ^ 1 for x in range(8)), tuple(f8(2, x) for x in range(8))):
        q = tuple(g[x] for x in p)
        if q not in ix: ix[q] = len(els); els.append(q)
assert len(els) == 56
T = [[ix[tuple(els[b][x] for x in els[a])] for b in range(56)] for a in range(56)]   # first a, then b

v = list(map(int, open(os.path.join(data, "partial23_voltages.txt")).read().split()))
t = int(round(len(v) ** .5)); assert t * t == len(v) == 529
a = [v[i * t:(i + 1) * t] for i in range(t)]
N = 56 * t; adj = [0] * N
for g in range(t):
    for h in range(t):
        if g != h:
            for x in range(56): adj[56 * g + x] |= 1 << (56 * h + T[x][a[g][h]])

bare = [0] * N; lines = open(os.path.join(data, "partial23_matchings.txt")).read().split("\n")
assert int(lines[0]) == t; pairs = set()
for l in lines[1:]:
    w = list(map(int, l.split()))
    if not w: continue
    g, h = w[:2]; assert g < h and sorted(w[2:]) == list(range(56)); pairs.add((g, h))
    for x, y in enumerate(w[2:]): bare[56 * g + x] |= 1 << (56 * h + y); bare[56 * h + y] |= 1 << (56 * g + x)
assert len(pairs) == t * (t - 1) // 2 and bare == adj

def bits(s):
    while s:
        b = s & -s; yield b.bit_length() - 1; s ^= b
for u in range(N):
    assert bin(adj[u]).count("1") == t - 1
    for h in range(t): assert bin(adj[u] >> (56 * h) & ((1 << 56) - 1)).count("1") == (h != u // 56)
    seen = 0
    for w in bits(adj[u]):
        assert adj[w] >> u & 1 and not adj[u] & adj[w]           # symmetric, no triangle
        r = adj[w] & ~(1 << u); assert not r & seen; seen |= r    # no 4-cycle
print(f"{N} leaves in {t} branches, perfect matchings between all branches, no triangle, no 4-cycle: ok", flush=True)

def positive_definite(M):
    M = [r[:] for r in M]; n = len(M); prev = 1
    for k in range(n):
        p = M[k][k]
        if p <= 0: return False
        for i in range(k + 1, n):
            f = M[i][k]
            for l in range(k + 1, i + 1): M[i][l] = (M[i][l] * p - f * M[k][l]) // prev
            for l in range(k + 1, i + 1): M[l][i] = M[i][l]
        prev = p
    return True
exp = [W.index(p[1] ^ p[0]) for p in els]; good = True
for name, m, act in (("8 points", 8, lambda i, x: els[x][i]), ("Z_7", 7, lambda i, x: (i + exp[x]) % 7)):
    n = m * t; D = [[0] * n for _ in range(n)]
    for g in range(t):
        for h in range(t):
            if g != h:
                for i in range(m): D[g * m + i][h * m + act(i, a[g][h])] += 1
    assert all(D[x][y] == D[y][x] for x in range(n) for y in range(x))
    # the added multiples of all-ones matrices vanish on functions with zero sum on every branch
    up = [[7 * m * (x == y) - m * D[x][y] + t for y in range(n)] for x in range(n)]
    lo = [[8 * m * (x == y) + m * D[x][y] + m * (x // m == y // m) for y in range(n)] for x in range(n)]
    r = positive_definite(up), positive_definite(lo); good &= all(r)
    print(f"action on {name}: 7 - H > 0: {r[0]}, H + 8 > 0: {r[1]}", flush=True)
print("PARTIAL GRAPH CHECK", "PASSED" if good else "FAILED"); sys.exit(not good)
