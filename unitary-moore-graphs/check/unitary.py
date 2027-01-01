"""Exact checks for the note "Unitary Moore graphs". Python 3.9+, standard library only, no floating point."""
import itertools, math
from fractions import Fraction as Q
# numbers a + b w, w a primitive cube root of unity, as pairs (a, b)
def mul(x, y): return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0] - x[1]*y[1])
def conj(x): return (x[0] - x[1], -x[1])
def neg(x): return (-x[0], -x[1])
ONE = (1, 0); W = [(1, 0), (0, 1), (-1, -1)]
def check_system(U, k, r, name):
    """U[i, j] is a dict {(row, column): number}. Checks U_ji = U_ij^*, unitarity and equation (1)."""
    row = {}
    for i in range(k):
        for j in range(k):
            if i == j: continue
            M = U[i, j]; assert U[j, i] == {(b, a): conj(z) for (a, b), z in M.items()}
            for (a, b), z in M.items(): row.setdefault((i, a), []).append((j, b, z))
    for i in range(k):
        for a in range(r):
            S = {}
            for l, c, z in row[i, a]:
                for j, b, t in row[l, c]:
                    p = mul(z, t); s = S.get((j, b), (0, 0)); S[j, b] = (s[0] + p[0], s[1] + p[1])
            for j, b, z in row[i, a]: s = S.get((j, b), (0, 0)); S[j, b] = (s[0] + z[0], s[1] + z[1])
            assert {x: v for x, v in S.items() if v != (0, 0)} == {(i, a): (k - 1, 0)}, name
            # unitarity of each block: rows of the block are orthonormal
        for j in range(k):
            if i == j: continue
            R = {}
            for (a, b), z in U[i, j].items(): R.setdefault(a, {})[b] = z
            for a in range(r):
                for a2 in range(r):
                    t = [mul(R[a][b], conj(R[a2][b])) for b in R[a] if b in R[a2]]; assert (sum(x[0] for x in t), sum(x[1] for x in t)) == ((1, 0) if a == a2 else (0, 0))
    print(f"ok   {name}: degree {k}, size {r}")
# 1. the formula for degree 21, size 3
U = {}; pt = [(u, a) for u in range(7) for a in range(3)]; E = [1, 2, 4]
for i, (u, a) in enumerate(pt):
    for j, (v, b) in enumerate(pt):
        if i == j: continue
        if u == v: U[i, j] = {(x, x): (-1, 0) for x in range(3)}; continue
        x, y = next((x, y) for x in range(3) for y in range(3) if x != y and (E[x] - E[y] - u + v) % 7 == 0); d = (a - b) % 3
        U[i, j] = {((x + c) % 3, (y + c) % 3): (ONE if c == 0 else neg(W[c*d % 3])) for c in range(3)}
check_system(U, 21, 3, "the formula of Theorem 4")
# 2. tripling with all triples of seven points
def triple(V, s, kappa, blocks, bouquets):
    v = 3*kappa - 2; B = [dict((x, n) for n, x in enumerate(b)) for b in blocks]; idx = []; tau = []
    for u in range(v):
        idx.append({b: n for n, b in enumerate(b for b in range(len(blocks)) if u in B[b])}); t = {}
        for f in bouquets[u]:
            assert sorted(x for b in f for x in blocks[b] if x != u) == [x for x in range(v) if x != u]
            for n in range(3): t[f[n]] = f[(n + 1) % 3]
        assert set(t) == set(idx[u]); tau.append(t)
    rho = len(idx[0]); U = {}; S = [(-1, 0), (1, 0), (1, 0)]
    for u in range(v):
        for a in range(3):
            for w in range(v):
                for b in range(3):
                    if (u, a) == (w, b): continue
                    if u == w: U[3*u + a, 3*w + b] = {(x, x): (-1, 0) for x in range(rho*s)}; continue
                    M = {}
                    for n in range(len(blocks)):
                        if u in B[n] and w in B[n]:
                            p, q = n, n
                            for c in range(3):
                                z = mul(S[c], W[c*(a - b) % 3])
                                for (e, f), t in V[B[n][u], B[n][w]].items(): M[idx[u][p]*s + e, idx[w][q]*s + f] = mul(z, t)
                                p, q = tau[u][p], tau[w][q]
                    U[3*u + a, 3*w + b] = M
    return U, 3*v, rho*s
V3 = {(i, j): {(0, 0): (-1, 0)} for i in range(3) for j in range(3) if i != j}; check_system(V3, 3, 1, "the system of the Petersen graph")
tr = list(itertools.combinations(range(7), 3)); bq = []
for u in range(7):
    o = [x for x in range(7) if x != u]; bq.append([tuple(tr.index(tuple(sorted((u,) + p))) for p in [(o[5], o[t])] + [(o[(t + i) % 5], o[(t - i) % 5]) for i in (1, 2)]) for t in range(5)])
U, k, r = triple(V3, 1, 3, tr, bq); check_system(U, k, r, "tripling with all 35 triples of 7 points")
# 3. rectangles: the sum of the transpositions that move one point is -1 (seminormal form, exact fractions)
def tableaux(shape):
    out = []
    def go(cur, path):
        if sum(cur) == sum(shape): out.append(tuple(path)); return
        for i in range(len(shape)):
            if cur[i] < shape[i] and (i == 0 or cur[i - 1] > cur[i]): c = list(cur); c[i] += 1; go(c, path + [(i, cur[i])])
    go([0]*len(shape), []); return out
def seminormal(shape):
    T = tableaux(shape); ix = {t: a for a, t in enumerate(T)}; S = []
    for i in range(sum(shape) - 1):
        M = {}
        for a, t in enumerate(T):
            (r1, c1), (r2, c2) = t[i], t[i + 1]; d = Q((c2 - r2) - (c1 - r1)); M[a, a] = 1/d; u = list(t); u[i], u[i + 1] = u[i + 1], u[i]; u = tuple(u)
            if u in ix: M[ix[u], a] = Q(1) if d > 0 else 1 - 1/(d*d)
        S.append(M)
    return S, len(T)
def prod(A, B):
    R = {}; 
    for (b, c), z in B.items(): R.setdefault(b, []).append((c, z))
    C = {}
    for (a, b), x in A.items():
        for c, z in R.get(b, ()): C[a, c] = C.get((a, c), 0) + x*z
    return {p: z for p, z in C.items() if z}
def add(A, B): C = dict(A); [C.__setitem__(p, C.get(p, 0) + z) for p, z in B.items()]; return {p: z for p, z in C.items() if z}
for q in (1, 2, 3):
    S, f = seminormal([q]*(q + 1)); I = {(a, a): Q(1) for a in range(f)}
    for i, s in enumerate(S): assert prod(s, s) == I and (i == 0 or prod(prod(s, S[i - 1]), s) == prod(prod(S[i - 1], s), S[i - 1]))
    X = {}
    for s in S: X = add(prod(prod(s, X), s), s)
    assert X == {(a, a): Q(-1) for a in range(f)}; print(f"ok   Lemma 1 for q = {q}: representation of S_{q*(q+1)} of dimension {f}")
# 4. the Petersen graph and the Hoffman-Singleton graph
def moore(P, k):
    n = k*k + 1; A = [[0]*n for _ in range(n)]; leaf = lambda b, x: 1 + k + (k - 1)*b + x
    for b in range(k):
        A[0][1 + b] = A[1 + b][0] = 1
        for x in range(k - 1):
            A[1 + b][leaf(b, x)] = A[leaf(b, x)][1 + b] = 1
            for c in range(k):
                if c != b: A[leaf(c, P[c, b][x])][leaf(b, x)] = 1
    return all(A[i][j] == A[j][i] and sum(x*y for x, y in zip(A[i], A[j])) + A[i][j] - (k - 1)*(i == j) == 1 for i in range(n) for j in range(n))
assert moore({(0, 1): [1, 0], (1, 0): [1, 0], (0, 2): [0, 1], (2, 0): [0, 1], (1, 2): [0, 1], (2, 1): [0, 1]}, 3)
pairs = list(itertools.combinations(range(6), 2)); syn = [m for m in itertools.combinations(pairs, 3) if len({x for p in m for x in p}) == 6]
tot = [frozenset(t) for t in itertools.combinations(syn, 5) if len({p for m in t for p in m}) == 15]; assert len(syn) == 15 and len(tot) == 6
def move(t, i, j): f = lambda x: j if x == i else i if x == j else x; return frozenset(tuple(sorted(tuple(sorted(map(f, p))) for p in m)) for m in t)
P = {(i, j): [tot.index(move(t, *sorted((i, j)))) for t in tot] for i in range(6) for j in range(6) if i != j}; assert all(all(P[p][x] != x for x in range(6)) for p in P)
for i in range(6): P[i, 6] = P[6, i] = list(range(6))
assert moore(P, 7); print("ok   the Petersen graph from S_2, the Hoffman-Singleton graph from the outer automorphism of S_6")
# 5. sizes
for q in range(1, 200):
    k = q*q + q + 1; g = math.gcd(2*q + 1, k); assert g == (3 if q % 3 == 1 else 1) and ((k - 2) % ((2*q + 1)//g) == 0) == (q in (1, 2, 7))
def dim(shape): h = math.prod(shape[i] - j + sum(1 for x in shape if x > j) - i - 1 for i in range(len(shape)) for j in range(shape[i])); return math.factorial(sum(shape))//h
assert [dim([q]*(q + 1)) for q in (1, 2, 3, 4, 7)] == [1, 5, 462, 1662804, 32103104214166146088869942000] and 5*math.comb(18, 6) == 92820 and 9*7 - 6 == 57 and 9*3 - 6 == 21
print("ok   sizes and dimensions"); print("UNITARY PASSED")
