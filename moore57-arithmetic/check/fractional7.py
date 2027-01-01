"""The fractional test of Section 5 on the Hoffman-Singleton graph (degree 7), exact integer arithmetic, standard library only.

A system on 4 branches consists of 4 sets of 6 leaves, perfect matchings between any two of them, no triangle and no 4-cycle. After relabelling
leaves the matchings from branch 0 are identities; the others are permutations a (1->2), b (1->3), c (2->3). Classes: up to relabelling
of leaves, with the order of the branches fixed. For every class the program decides exactly
  (i)  whether -3 <= H <= 2 on functions with zero sum on every branch (rational elimination);
  (ii) whether the free pairs can be split fractionally into sets with one leaf in each branch and all pairs free. A negative answer is
       certified by integer weights from data/degree7_weights.json (every such set has weight <= 0, all free pairs together > 0),
       a positive answer by an explicit partition into 18 sets.
Expected: 203 classes, 8 satisfy (i), exactly one satisfies (ii), and that one occurs in the Hoffman-Singleton graph."""
import itertools, json, os, sys
from fractions import Fraction as F
here = os.path.dirname(os.path.abspath(__file__)); R6 = range(6); ident = tuple(R6)
mul = lambda p, q: tuple(q[p[i]] for i in R6); inv = lambda p: tuple(p.index(i) for i in R6); disjoint = lambda *P: all(len({p[i] for p in P}) == len(P) for i in R6)
derangements = [p for p in itertools.permutations(R6) if all(p[i] != i for i in R6)]
def cycles(p):
    s, o = set(), []
    for i in R6:
        c = 0
        while i not in s: s.add(i); i = p[i]; c += 1
        if c: o.append(c)
    return tuple(sorted(o, reverse=True))
def graph(a, b, c):
    N = [set() for _ in range(24)]
    for x, y, p in ((0, 1, ident), (0, 2, ident), (0, 3, ident), (1, 2, a), (1, 3, b), (2, 3, c)):
        for i in R6: N[6 * x + i].add(6 * y + p[i]); N[6 * y + p[i]].add(6 * x + i)
    return N
def girth5(N):
    for u in range(24):
        s = set(N[u])
        for w in N[u]:
            r = N[w] - {u}
            if r & s: return False
            s |= r
    return True
def free_sets(N):
    f = []
    for u in range(24):
        s = {u} | N[u]
        for w in N[u]: s |= N[w]
        f.append({v for v in range(24) if v // 6 != u // 6 and v not in s})
    S = [(p, q, r, s) for p in range(6) for q in sorted(f[p]) if q // 6 == 1 for r in sorted(f[p] & f[q]) if r // 6 == 2 for s in sorted(f[p] & f[q] & f[r]) if s // 6 == 3]
    return [(u, v) for u in range(24) for v in sorted(f[u]) if u < v], S
def psd(M):
    M = [[F(x) for x in r] for r in M]; n = len(M)
    for k in range(n):
        p = M[k][k]
        if p < 0 or (p == 0 and any(M[k][l] for l in range(k + 1, n))): return False
        if p:
            for i in range(k + 1, n):
                g = M[i][k] / p
                if g: M[i] = [x - g * y for x, y in zip(M[i], M[k])]
    return True
def spectrum_ok(N):
    B = [(6 * x + i, 6 * x + 5) for x in range(4) for i in range(5)]
    form = lambda d, s: [[sum(e * g * (d * (u == v) + s * (v in N[u])) for u, e in ((p, 1), (q, -1)) for v, g in ((r, 1), (t, -1))) for r, t in B] for p, q in B]
    return psd(form(2, -1)) and psd(form(3, 1))
def partition(P, S):
    by = {p: [] for p in P}
    for s in S:
        for p in itertools.combinations(s, 2): by[p].append(s)
    def go(left, chosen):
        if not left: return chosen
        p = min(left, key=lambda q: sum(all(z in left for z in itertools.combinations(s, 2)) for s in by[q]))
        for s in by[p]:
            z = set(itertools.combinations(s, 2))
            if z <= left:
                r = go(left - z, chosen + [s])
                if r: return r
        return None
    return go(frozenset(P), [])
def classes():
    rep = {}
    for d in derangements: rep.setdefault(cycles(d), d)
    for a in rep.values():
        cen = [g for g in itertools.permutations(R6) if mul(mul(inv(g), a), g) == a]; done = set()
        for b in derangements:
            if not disjoint(ident, a, b): continue
            for c in derangements:
                if (b, c) in done or not girth5(graph(a, b, c)): continue
                done |= {(mul(mul(inv(g), b), g), mul(mul(inv(g), c), g)) for g in cen}; yield a, b, c
def main():
    W = json.load(open(os.path.join(here, "..", "data", "degree7_weights.json"))); n = good = frac = bad = 0; winner = None
    for a, b, c in classes():
        n += 1; N = graph(a, b, c); P, S = free_sets(N); assert len(P) == 108; good += spectrum_ok(N); key = "".join(map(str, a + b + c))
        if key in W:
            w = dict(zip(P, W[key])); bad += len(W[key]) != 108 or any(type(x) is not int for x in W[key]) or sum(w.values()) <= 0 or any(sum(w[p] for p in itertools.combinations(s, 2)) > 0 for s in S)
        else:
            r = partition(P, S); frac += 1; winner = (a, b, c); bad += r is None or len(r) != 18
    a, b, c = winner; types = [cycles(x) for x in (a, b, c, mul(a, mul(c, inv(b))))]
    sys.path.insert(0, here); from sign_identity import hoffman_singleton
    A = hoffman_singleton(); B = [y for y in range(50) if A[0][y]]; L = [[z for z in range(1, 50) if A[q][z]] for q in B]; real = set()
    for T in itertools.combinations(range(7), 3):                  # cycle type of the matching product around every triple of branches
        to = lambda u, k: next(z for z in L[k] if A[u][z]); x, y, z = T; real.add(cycles(tuple(L[x].index(to(to(to(u, y), z), x)) for u in L[x])))
    print(f"{n} classes on 4 branches, {good} satisfy the eigenvalue condition, {frac} passes the fractional test")
    print("cycle types of its four triples:", types, "; in the Hoffman-Singleton graph:", sorted(real))
    ok = (n, good, frac, bad) == (203, 8, 1, 0) and set(types) == real == {(2, 2, 2)}
    print("DEGREE 7 CHECK", "PASSED" if ok else "FAILED"); return not ok
if __name__ == "__main__": sys.exit(main())
