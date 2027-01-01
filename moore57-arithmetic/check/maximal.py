"""No 24th branch can be added to the partial graph on 23 branches (first program, standard library Python).

Suppose P is contained in a Moore graph and w is a leaf of a missing branch. Then w has exactly one neighbour in each of the
23 branches. Two of these 23 leaves are never adjacent (triangle) and have no common neighbour in P (4-cycle). Call such a pair free.
So the neighbours of w form a transversal clique of the graph of free pairs. This program lists all of them through one leaf of
branch 0. The group G (order 56, left translations) is verified to preserve P and is transitive on the leaves of branch 0,
so the answer for one leaf is the answer for all.

Usage: maximal.py [file ...]; default data/partial23_matchings.txt"""
import os, sys
here = os.path.dirname(os.path.abspath(__file__)); data = os.path.join(here, "..", "data"); sys.setrecursionlimit(10000)

def f8(a, b):
    r = 0
    for i in range(3):
        if b >> i & 1: r ^= a << i
    for i in (4, 3):
        if r >> i & 1: r ^= 0b1011 << (i - 3)
    return r
els = [tuple(range(8))]; ix = {els[0]: 0}
for p in els:
    for g in (tuple(x ^ 1 for x in range(8)), tuple(f8(2, x) for x in range(8))):
        q = tuple(g[x] for x in p)
        if q not in ix: ix[q] = len(els); els.append(q)
T = [[ix[tuple(els[b][x] for x in els[a])] for b in range(56)] for a in range(56)]
n = 56; block = (1 << n) - 1
def bits(s):
    while s:
        b = s & -s; yield b.bit_length() - 1; s ^= b

def run(path):
    L = open(path).read().split("\n"); t = int(L[0]); V = n * t; adj = [0] * V
    for l in L[1:]:
        w = list(map(int, l.split()))
        if not w: continue
        g, h = w[:2]; assert sorted(w[2:]) == list(range(n))
        for x, y in enumerate(w[2:]): adj[n * g + x] |= 1 << (n * h + y); adj[n * h + y] |= 1 << (n * g + x)
    free = [0] * V; full = (1 << V) - 1
    for u in range(V):
        s = adj[u] | 1 << u
        for w in bits(adj[u]): s |= adj[w]
        assert bin(s).count("1") == 1 + (t - 1) ** 2               # all paths of length <= 2 end in different leaves
        free[u] = full & ~s & ~(block << (n * (u // n)))
        assert bin(free[u]).count("1") == (t - 1) * (57 - t)
    for g in range(n):
        p = [n * (u // n) + T[g][u % n] for u in range(V)]
        assert all(adj[p[u]] >> p[w] & 1 for u in range(V) for w in bits(adj[u]))
    count = nodes = 0; depth = 0
    def rec(C, left, d):
        nonlocal count, nodes, depth
        nodes += 1; depth = max(depth, d)
        if not left: count += 1; return
        best = None; m = n + 1
        for x in left:
            k = bin(C >> (n * x) & block).count("1")
            if k < m: m, best = k, x
            if not k: return
        rest = [x for x in left if x != best]
        for w in bits(C & block << (n * best)): rec(C & free[w], rest, d + 1)
    rec(free[0], list(range(1, t)), 1)
    print(f"{os.path.basename(path)}: t = {t}, possible new leaves through leaf (0,0): {count}; greatest depth of the search {depth}; {nodes} nodes", flush=True)
    return count
if __name__ == "__main__":
    fs = sys.argv[1:] or [os.path.join(data, "partial23_matchings.txt")]; r = [run(f) for f in fs]
    if len(sys.argv) == 1: print("MAXIMALITY CHECK", "PASSED" if r == [0] else "FAILED"); sys.exit(r != [0])
