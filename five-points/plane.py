#!/usr/bin/env python3
"""Five points of the plane are determined by their ten triangles. Exact computation, needs sympy; about a minute.
usage: python3 plane.py            (or: uv run --with sympy python plane.py)

1. A set of five points gives a pattern: which of its ten distances are equal. We list every pair of different patterns with the same triangles.
2. For each pair we ask for lengths, all different and none zero, for which both patterns are flat. A pattern is flat when the Gram determinant of
   every four of its points is zero. These are polynomial equations in the squared lengths; the longest is set to 1 only by scaling, so any one may be.
3. A factor that is a length or a difference of two lengths cannot be zero and is divided out. If the Groebner basis becomes 1, there is no solution,
   not even in complex numbers. If a solution would force two lengths to be equal, the pattern was a poorer one, and that one is in the list itself."""
import itertools as I, sys
from collections import Counter
from multiprocessing import Pool
import sympy as sp

N = 5; PA = [(i, j) for j in range(1, N) for i in range(j)]; IX = {e: k for k, e in enumerate(PA)}
PERM = [[IX[tuple(sorted((p[a], p[b])))] for a, b in PA] for p in I.permutations(range(N))]
TRI = [(IX[a, b], IX[a, c], IX[b, c]) for a, b, c in I.combinations(range(N), 3)]; CLOSE = [[t for t in TRI if max(t) == e] for e in range(10)]
least = lambda w: min(tuple(w[i] for i in p) for p in PERM)

def patterns():                                                    # all patterns up to renaming points and lengths, grown point by point
    level = {()}
    for v in range(1, N):
        m = v * (v + 1) // 2; Q = [[IX[tuple(sorted((p[a], p[b])))] for a, b in PA[:m]] for p in I.permutations(range(v + 1))]; new = set()
        for w in level:
            stack = [(w, max(w, default=-1) + 1)]
            while stack:
                u, k = stack.pop()
                if len(u) < m: stack += [(u + (c,), max(k, c + 1)) for c in range(k + 1)]; continue
                new.add(min(tuple(d.setdefault(u[i], len(d)) for i in p) for p in Q for d in [{}]))
        level = new
    return sorted(level)

def twins(w):                                                      # all patterns, in the same lengths, with the same triangles as w
    D = Counter(tuple(sorted(w[i] for i in t)) for t in TRI); left = Counter(w); out = set()
    def go(u):
        e = len(u)
        if e == 10: out.add(least(u)); return
        for c in list(left):
            if left[c]:
                took = []; ok = True
                for t in CLOSE[e]:
                    x = tuple(sorted((u + (c,))[i] for i in t))
                    if D[x] == 0: ok = False; break
                    D[x] -= 1; took.append(x)
                if ok: left[c] -= 1; go(u + (c,)); left[c] += 1
                for x in took: D[x] += 1
    go(()); return out - {least(w)}

def pairs(L):
    out = set()
    for w in L:
        for u in twins(w):
            out.add(min((tuple(d.setdefault(a[i], len(d)) for i in p), least(tuple(d[c] for c in b))) for a, b in ((w, u), (u, w)) for p in PERM for d in [{}]))
    return sorted(out)

def flat(w, X, size=4):
    m = {}
    for (i, j), c in zip(PA, w): m[i, j] = m[j, i] = X[c]
    g = lambda o, i, j: 2 * m[o, i] if i == j else m[o, i] + m[o, j] - m[i, j]
    return [sp.expand(sp.Matrix(size - 1, size - 1, lambda r, s: g(q[0], q[r + 1], q[s + 1])).det(method="berkowitz")) for q in I.combinations(range(N), size)]

def impossible(P, V):                                              # P: polynomials, V: the lengths other than the one set to 1
    bad = [v for v in V] + [v - 1 for v in V] + [u - v for u, v in I.combinations(V, 2)]; bad = {sp.expand(s * b) for b in bad for s in (1, -1)}
    for _ in range(6):
        Q = []
        for p in P:
            if p == 0: continue
            keep = [f for f, _ in sp.factor_list(p)[1] if sp.expand(f) not in bad]
            if not keep: return True                               # a product of numbers that are not zero
            Q.append(sp.expand(sp.Mul(*keep)))
        G = sp.groebner(Q, *V, order="grevlex")
        if G.exprs == [1] or any(G.reduce(b)[1] == 0 for b in bad): return True    # no solution, or two lengths forced to be equal
        if set(G.exprs) == set(P): return False
        P = list(G.exprs)
    return False

def check(pair):
    k = max(pair[0]) + 1; X = sp.symbols(f"x0:{k}"); return impossible([p.subs(X[-1], 1) for w in pair for p in flat(w, X)], X[:-1])

if __name__ == "__main__":
    L = patterns(); P = pairs(L); print(len(L), "patterns of equal distances on five points;", len(P), "pairs of different patterns with the same triangles", flush=True)
    with Pool() as pool: R = pool.map(check, P, chunksize=1)
    print("pairs that cannot both be flat:", sum(R), "of", len(P))
    # controls: the same test must not reject what exists
    a, b = (0, 1, 2, 2, 3, 4, 3, 4, 0, 1), (0, 1, 2, 2, 3, 4, 4, 1, 3, 0); X = sp.symbols("x0:5"); space = [p.subs(X[-1], 1) for w in (a, b) for p in flat(w, X, 5)]
    square = {(0, 1): 0, (1, 2): 0, (2, 3): 0, (0, 3): 0, (0, 2): 1, (1, 3): 1, (0, 4): 2, (1, 4): 2, (2, 4): 2, (3, 4): 2}; Y = sp.symbols("x0:3")
    ok = not impossible(space, X[:-1]) and not impossible([p.subs(Y[-1], 1) for p in flat([square[e] for e in PA], Y)], Y[:-1])
    print("controls, the pair in space and a square with its centre are not rejected:", ok)
    print("FIVE POINTS OF THE PLANE ARE DETERMINED BY THEIR TRIANGLES" if all(R) and ok else "NOT SHOWN"); sys.exit(not (all(R) and ok))
