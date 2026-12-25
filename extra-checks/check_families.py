"""Test of the formulas printed in the article, typed in again from its text. Not a part of any proof.
Theorem A, Proposition 3.1, Theorem B, Proposition 4.1, the derivation from Girard et al., 17 planes in R^5, 44 planes in R^8.
Standard library, floats with tolerance 1e-9; every value that occurs is one of finitely many well separated numbers."""
import math, cmath, itertools, sys

if not __debug__:
    raise SystemExit('run this without -O: its checks are assert statements')
EPS = 1e-9
pi = math.pi


def zeros(m): return [[0.0] * m for _ in range(m)]
def put(M, r, c, B):
    for i, row in enumerate(B):
        for j, x in enumerate(row): M[r + i][c + j] = x
def tp(B): return [list(r) for r in zip(*B)]
def mul(A, B):
    Bt = list(zip(*B)); return [[sum(a * b for a, b in zip(r, c)) for c in Bt] for r in A]
def scal(c, B): return [[c * x for x in r] for r in B]
def add(A, B): return [[x + y for x, y in zip(r, s)] for r, s in zip(A, B)]
def R(t): return [[math.cos(t), -math.sin(t)], [math.sin(t), math.cos(t)]]
def F(t): return [[math.cos(t), math.sin(t)], [math.sin(t), -math.cos(t)]]


def check(name, Ms, m, expect):
    """all symmetric, square I, trace 0, pairwise orthogonal, right number"""
    assert len(Ms) == expect, (name, m, len(Ms), expect)
    flat = []
    for S in Ms:
        nz = [[(j, x) for j, x in enumerate(r) if abs(x) > 1e-14] for r in S]
        for i in range(m):
            for j in range(m): assert abs(S[i][j] - S[j][i]) < EPS, (name, 'not symmetric')
        for i in range(m):
            row = [0.0] * m
            for k, x in nz[i]:
                for j, y in nz[k]: row[j] += x * y
            for j in range(m): assert abs(row[j] - (i == j)) < EPS, (name, 'square is not I')
        assert abs(sum(S[i][i] for i in range(m))) < EPS, (name, 'trace')
        flat.append({(i, j): x for i in range(m) for j, x in nz[i]})
    for a in range(len(flat)):
        for b in range(a):
            u, w = (flat[a], flat[b]) if len(flat[a]) < len(flat[b]) else (flat[b], flat[a])
            assert abs(sum(x * w.get(k, 0.0) for k, x in u.items())) < 1e-8, (name, m, a, b, 'not orthogonal')
    return len(Ms)


def family_A(m):
    v = m // 2; out = []
    for s in range(v):
        for k in range(v):
            A, B = zeros(m), zeros(m)
            t = lambda p: pi * k * (2 * p - s) / v
            for p in range(v):
                c = (s - p) % v
                if (2 * p - s) % v:
                    q = min(p, c)
                    put(A, 2 * p, 2 * c, F(t(q))); put(B, 2 * p, 2 * c, R(t(p)))
                else:
                    assert p == c and abs(abs(math.cos(t(p))) - 1) < EPS
                    put(A, 2 * p, 2 * p, scal(math.cos(t(p)), [[1, 0], [0, -1]]))
                    put(B, 2 * p, 2 * p, scal(math.cos(t(p)), [[0, 1], [1, 0]]))
            out += [A, B]
    return out


def hadamard(n):
    """Sylvester doubling and Paley I"""
    if n == 1: return [[1]]
    q = n - 1
    if n % 4 == 0 and all(q % d for d in range(2, int(q ** .5) + 1)):
        chi = lambda a: 0 if a % q == 0 else (1 if pow(a, (q - 1) // 2, q) == 1 else -1)
        H = [[1] * n] + [[-1] + [1 if i == j else chi(j - i) for j in range(q)] for i in range(q)]
    else:
        h = hadamard(n // 2); H = [r + r for r in h] + [r + [-x for x in r] for r in h]
    for a in range(n):
        for b in range(a): assert sum(x * y for x, y in zip(H[a], H[b])) == 0
    return H


def matchings(n):
    """n even: complete graph on n points into n-1 perfect matchings"""
    return [[(n - 1, r)] + [((r + i) % (n - 1), (r - i) % (n - 1)) for i in range(1, n // 2)] for r in range(n - 1)]


def between_blocks(m, rest):
    u = m // 4; out = []
    for M in rest:
        for k in range(u):
            for b in (0, 1):
                for d in (1, -1):
                    S = zeros(m)
                    for j, (p, q) in enumerate(M):
                        X = mul(R(2 * pi * j * k / u + b * pi / 2), [[1, 0], [0, d]])
                        put(S, 2 * p, 2 * q, X); put(S, 2 * q, 2 * p, tp(X))
                    out.append(S)
    return out


def blocks4(S, aside, small):
    """write 4x4 blocks small[j] on the coordinates of the planes joined by edge j of the matching that was set aside"""
    for j, (p, q) in enumerate(aside):
        idx = [2 * p, 2 * p + 1, 2 * q, 2 * q + 1]
        for a in range(4):
            for b in range(4): S[idx[a]][idx[b]] = small[j][a][b]


def family_B(m):
    u = m // 4; H = hadamard(m); out = []
    H = [[x * H[0][j] for j, x in enumerate(r)] for r in H]; assert all(x == 1 for x in H[0])
    for r in H[1:]:
        S = zeros(m)
        for i in range(m): S[i][i] = float(r[i])
        out.append(S)
    MM = matchings(2 * u); aside, rest = MM[0], MM[1:]
    out += between_blocks(m, rest)
    three = [[(0, 1), (2, 3)], [(0, 2), (1, 3)], [(0, 3), (1, 2)]]
    def sm(M, vals):
        S = zeros(4)
        for (a, b), x in zip(M, vals): S[a][b] = S[b][a] = float(x)
        return S
    P = [sm(M, (1, 1)) for M in three]; Q = [sm(M, (1, -1)) for M in three]
    for r in range(3):
        A, B = mul(P[r], Q[(r + 1) % 3]), mul(Q[(r + 1) % 3], P[r])
        assert all(abs(x + y) < EPS for s, t in zip(A, B) for x, y in zip(s, t)), 'P and Q do not anticommute'
    for r in range(3):
        for k in range(u):
            for b in (0, 1):
                S = zeros(m)
                blocks4(S, aside, [add(scal(math.cos(t), P[r]), scal(math.sin(t), Q[(r + 1) % 3]))
                                   for t in (2 * pi * j * k / u + b * pi / 2 for j in range(u))])
                out.append(S)
    return out


def family_quat(m):
    u = m // 4
    def qm(a, b):
        w, x, y, z = a; W, X, Y, Z = b
        return (w*W - x*X - y*Y - z*Z, w*X + x*W + y*Z - z*Y, w*Y - x*Z + y*W + z*X, w*Z + x*Y - y*X + z*W)
    e = [(0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]; one = [tuple(float(i == j) for i in range(4)) for j in range(4)]
    E = {(a, b): tp([list(qm(qm(e[a], x), e[b])) for x in one]) for a in range(3) for b in range(3)}
    MM = matchings(2 * u); out = between_blocks(m, MM[1:])
    for a in range(3):
        for b in range(3):
            for k in range(u):
                S = zeros(m)
                blocks4(S, MM[0], [add(scal(math.cos(t), E[a, b]), scal(math.sin(t), E[a, (b + 1) % 3]))
                                   for t in (2 * pi * j * k / u for j in range(u))])
                out.append(S)
    return out


def girard(v):
    """real 2v x 2v matrices of x -> U conj(x) and x -> Hx"""
    def real(M, anti):
        S = zeros(2 * v)
        for i in range(v):
            for j in range(v):
                a, b = M[i][j].real, M[i][j].imag
                B = [[a, b], [b, -a]] if anti else [[a, -b], [b, a]]
                put(S, 2 * i, 2 * j, B)
        return S
    Us = []
    for k in range(v): Us.append([[cmath.exp(2j * pi * i * k / v) if i == j else 0j for j in range(v)] for i in range(v)])
    MM = matchings(v); Hs = []
    for M in MM:
        for k in range(v // 2):
            U = [[0j] * v for _ in range(v)]
            for j, (p, q) in enumerate(M): U[p][q] = U[q][p] = cmath.exp(4j * pi * j * k / v)
            Us.append(U)
            for b in (0, 1):
                H = [[0j] * v for _ in range(v)]
                for j, (p, q) in enumerate(M):
                    z = cmath.exp(4j * pi * j * k / v) * 1j ** b; H[p][q] = z; H[q][p] = z.conjugate()
                Hs.append(H)
    assert len(Us) == v * (v + 1) // 2
    d = [[(1 if i < v // 2 else -1) + 0j if i == j else 0j for j in range(v)] for i in range(v)]
    return [real(U, 1) for U in Us] + [real([[1j * x for x in r] for r in U], 1) for U in Us] + [real(H, 0) for H in Hs + [d]]


D = lambda m: (m - 1) * (m + 2) // 2
print('Theorem A    :', {m: 2 * check('A', family_A(m), m, m * m // 2) for m in range(2, 17, 2)})
print('Theorem B    :', {m: 2 * check('B', family_B(m), m, D(m)) for m in (4, 8, 12, 16, 20)}, '| (m-1)(m+2):', [(m - 1) * (m + 2) for m in (4, 8, 12, 16, 20)])
print('Prop. 4.1    :', {m: 2 * check('Q', family_quat(m), m, (m * m + m // 2) // 2) for m in (4, 8, 12, 16)})
print('Girard et al.:', {2 * v: 2 * check('G', girard(v), 2 * v, 2 * v * v + 1) for v in (2, 4, 6)})


# --- planes, from spanning vectors
def proj(vs):
    n = len(vs[0]); basis = []
    for w in vs:
        for b in basis:
            c = sum(x * y for x, y in zip(w, b)); w = [x - c * y for x, y in zip(w, b)]
        l = math.sqrt(sum(x * x for x in w))
        if l > 1e-9: basis.append([x / l for x in w])
    return [[sum(b[i] * b[j] for b in basis) for j in range(n)] for i in range(n)], len(basis)
trp = lambda A, B: sum(x * y for r, s in zip(A, B) for x, y in zip(r, s))
e = [[1., 0, 0, 0, 0], [0, 1., 0, 0, 0], [0, 0, 1., 0, 0]]
om = [[0, 0, 0, math.cos(2 * pi * i / 3), math.sin(2 * pi * i / 3)] for i in range(3)]
et = [[0, 0, 0, -math.sin(2 * pi * i / 3), math.cos(2 * pi * i / 3)] for i in range(3)]
comb = lambda *cv: [sum(c * v[i] for c, v in cv) for i in range(5)]
sgn = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
planes = [('a', i, [e[i], om[i]]) for i in range(3)]
planes += [('b', i, [comb((2, e[i]), (ep, e[i - 1])), comb((1, e[(i + 1) % 3]), (-2 * ep, et[i]))]) for i in range(3) for ep in (1, -1)]
for kind in 'cd':
    for s in sgn:
        vs = []
        for i in range(3):
            w = comb((3, e[i]), (-1, e[0]), (-1, e[1]), (-1, e[2]), (2, et[i])) if kind == 'c' else \
                comb((18, e[i]), (-6, e[0]), (-6, e[1]), (-6, e[2]), (-5 * math.sqrt(3), om[i]), (-3, et[i]))
            vs.append([w[j] * (s[j] if j < 3 else 1) for j in range(5)])
        assert all(abs(sum(v[j] for v in vs)) < 1e-9 for j in range(5)) or s != (1, 1, 1)
        planes.append((kind, s, vs))
Ps = []
for k, i, vs in planes:
    P, rk = proj(vs); assert rk == 2, (k, i, rk); Ps.append(P)
vals = {}
for a in range(17):
    for b in range(a):
        ka, kb = sorted((planes[a][0], planes[b][0])); key = ka + kb
        if key == 'bb': key += ' same i' if planes[a][1] == planes[b][1] else ' other i'
        vals.setdefault(key, set()).add(round(trp(Ps[a], Ps[b]), 9))
print('17 planes, traces:', {k: sorted(v) for k, v in sorted(vals.items())}, '| limit 4/5')
expect = {'aa': 1/4, 'cc': 2/5, 'dd': 58/125, 'bb same i': 18/25, 'bb other i': 13/25, 'ad': 19/25}
for k, v in vals.items(): assert len(v) == 1 and abs(min(v) - expect.get(k, 4/5)) < 1e-8, k
G = [[trp(A, B) for B in Ps] for A in Ps]; PP = [[mul(A, B) for B in Ps] for A in Ps]
T = [[[sum(PP[i][j][x][y] * Ps[k][y][x] for x in range(5) for y in range(5)) for k in range(17)] for j in range(17)] for i in range(17)]
autos = []
def go(p):
    n = len(p)
    if n == 17: autos.append(tuple(p)); return
    for c in range(17):
        if c in p or any(abs(G[i][n] - G[p[i]][c]) > 1e-7 for i in range(n)): continue
        if any(abs(T[i][j][n] - T[p[i]][p[j]][c]) > 1e-7 for i in range(n) for j in range(i)): continue
        go(p + [c])
go([])
orb = {tuple(sorted({a[i] for a in autos})) for i in range(17)}
print('17 planes, symmetries:', len(autos), '| orbits:', sorted((''.join(sorted({planes[i][0] for i in o})), len(o)) for o in orb))

I2 = [[1, 0], [0, 1]]; L = {'I': I2, 'X': [[0, 1], [1, 0]], 'Z': [[1, 0], [0, -1]], 'Y': [[0, -1], [1, 0]]}
kron = lambda A, B: [[a * b for a in r for b in s] for r in A for s in B]
W = lambda w: kron(kron(L[w[0]], L[w[1]]), L[w[2]])
names = [''.join(w) for w in itertools.product('IXYZ', repeat=3) if ''.join(w) != 'III' and w.count('Y') % 2 == 0]
assert len(names) == 35; check('35', [[list(map(float, r)) for r in W(n)] for n in names], 8, 35)
def label(M):
    hit = [n for n in names if abs(abs(trp(M, W(n))) - 8) < 1e-9]; assert len(hit) == 1; return hit[0]
one8 = W('III'); used = []; pl = []
for a, b in (('IXZ', 'ZIZ'), ('IZZ', 'ZII'), ('IIZ', 'XZI'), ('IXI', 'ZIX'), ('IXX', 'XII')):
    A, B = W(a), W(b); assert mul(A, B) == mul(B, A); used.append([a, b, label(mul(A, B))])
    for x in (1, -1):
        for y in (1, -1): pl.append(('i', len(used), x, scal(.25, mul(add(one8, scal(x, A)), add(one8, scal(y, B))))))
for c, a, b in (('ZYY', 'XIZ', 'XIX'), ('IYY', 'XXZ', 'ZXZ'), ('ZZI', 'XXI', 'XYY'), ('IZI', 'YIY', 'IIX')):
    C, A, B = W(c), W(a), W(b); assert mul(A, B) == scal(-1, mul(B, A)) and mul(C, A) == mul(A, C) and mul(C, B) == mul(B, C)
    used.append([c, a, b, label(mul(C, A)), label(mul(C, B))])
    for x in (1, -1):
        for t in (0, 2 * pi / 3, 4 * pi / 3):
            pl.append(('ii', len(used), x, scal(.25, mul(add(one8, scal(x, C)), add(one8, add(scal(math.cos(t), A), scal(math.sin(t), B)))))))
flat = sorted(x for s in used for x in s); assert flat == sorted(names), 'the nine sets are not a division of the 35 matrices'
seen = {}
for i, (k, s, x, P) in enumerate(pl):
    Q = mul(P, P); assert all(abs(P[a][b] - Q[a][b]) < EPS and abs(P[a][b] - P[b][a]) < EPS for a in range(8) for b in range(8))
    assert abs(sum(P[a][a] for a in range(8)) - 2) < EPS
    for j in range(i):
        k2, s2, x2, P2 = pl[j]; key = 'different sets' if s != s2 else k + (' equal sign of c' if k == 'ii' and x == x2 else ' same set')
        seen.setdefault(key, set()).add(abs(round(trp(P, P2), 9)))
print('44 planes:', len(pl), '|', {k: sorted(v) for k, v in seen.items()}, '| limit 1/2')
print('ALL OK')
