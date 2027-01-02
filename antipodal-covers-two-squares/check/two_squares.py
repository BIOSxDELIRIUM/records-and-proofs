#!/usr/bin/env python3
"""Antipodal covers of complete graphs and sums of two squares: the check.

For every parameter set (n, r, c) the program
  1. searches for D_F, D_a, D_b and for local lattices (kernel + glued pieces + unimodular rest) at all primes p | 2rn(a-b);
  2. verifies what it found from scratch with explicit matrices in exact arithmetic (function verify);
  3. if nothing is found, shows that the necessary local conditions have no common solution (class Outer);
  4. compares the outcome with Theorems 1 and 2 of the note (function blocked).
The search does not use the theorems. Python 3.9+, standard library only.

    python3 check/two_squares.py            n <= 1300, about two minutes
    python3 check/two_squares.py 4000       n <= 4000, a few minutes more
"""
import sys, json, time, random
from fractions import Fraction as Fr
from itertools import product
from math import isqrt, gcd
from functools import lru_cache

R4 = range(4)

# ---------------------------------------------------------------- parameters
def cover(n, r, c):
    d = n - 2 - r * c
    disc = d * d + 4 * (n - 1)
    s = isqrt(disc)
    if s * s != disc:
        return None
    a, b = (d + s) // 2, (d - s) // 2
    assert a * b == 1 - n and a + b == d
    ma, ea = divmod(-b * n * (r - 1), a - b)
    mb, eb = divmod(a * n * (r - 1), a - b)
    if ea or eb:
        return None
    P = [[1, n - 1, (r - 1) * (n - 1), r - 1], [1, -1, 1 - r, r - 1], [1, a, -a, -1], [1, b, -b, -1]]
    return P, [1, n - 1, ma, mb]


def pnumbers(P, m, N):
    """p[i][j][h] = p^h_ij; None if some value is negative or not an integer."""
    k = P[0]
    out = [[[0] * 4 for _ in R4] for _ in R4]
    for i in R4:
        for j in range(i, 4):
            for h in R4:
                s = sum(m[t] * P[t][i] * P[t][j] * P[t][h] for t in R4)
                q, rem = divmod(s, N * k[h])
                if rem or q < 0:
                    return None
                out[i][j][h] = out[j][i][h] = q
    return out


def feasible(n, r, c, full=True):
    """full=False: integrality, p^h_ij >= 0 and handshake only (the "admissible" sets of the note);
    full=True: also the Krein conditions and the absolute bound."""
    if n - 2 - (r - 1) * c < 0:
        return None
    g = cover(n, r, c)
    if g is None:
        return None
    P, m = g
    N, k = r * n, P[0]
    p = pnumbers(P, m, N)
    if p is None:
        return None
    assert p[1][1][2] == c and p[1][2][1] == (r - 1) * c and p[1][1][3] == 0 and p[1][2][3] == n - 1 and p[1][3][2] == 1
    for h in (1, 2, 3):
        for l in (1, 2, 3):
            if k[h] * p[h][l][h] % 2:
                return None
    if not full:
        return P, m
    L = ((n - 1) * (r - 1)) ** 2
    for i in R4:
        for j in range(i, 4):
            tot = 0
            for h in R4:
                q = sum(P[i][l] * P[j][l] * P[h][l] * (L // k[l] ** 2) for l in R4)
                if q < 0:
                    return None
                if q:
                    tot += m[h]
            if tot > (m[i] * m[j] if i != j else m[i] * (m[i] + 1) // 2):
                return None
    return P, m


def rows(nmax, full=True):
    """All (n,r,c) with n >= 3, from ab = -(n-1), rc = n-2-a-b."""
    for n in range(3, nmax + 1):
        seen = set()
        for a in range(1, n):
            if (n - 1) % a:
                continue
            rc = n - 2 - a + (n - 1) // a
            for r in range(2, rc + 1):
                if rc % r == 0:
                    seen.add((r, rc // r))
        for r, c in sorted(seen):
            g = feasible(n, r, c, full)
            if g:
                yield n, r, c, g[0], g[1]


def primes_of(x):
    x, out, q = abs(x), [], 2
    while q * q <= x:
        if x % q == 0:
            out.append(q)
            while x % q == 0:
                x //= q
        q += 1
    if x > 1:
        out.append(x)
    return out


def vp(x, p):
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v

# ---------------------------------------------------------------- square classes over Q_p, used in the search
# class of a number: odd p: bit 0 = odd valuation, bit 1 = non-residue; p = 2: bit 0 valuation, bit 1 u=3,7, bit 2 u=3,5
# class of a space: class of the determinant + 8 * (Hasse symbol = -1)
def code(x, p):
    x = Fr(x)
    y = x.numerator * x.denominator
    v = 0
    while y % p == 0:
        y //= p
        v += 1
    if p == 2:
        u = y % 8
        return (v & 1) | ((u in (3, 7)) << 1) | ((u in (3, 5)) << 2)
    return (v & 1) | ((pow(y, (p - 1) // 2, p) != 1) << 1)


def hil(x, y, p):
    if p == 2:
        return ((x >> 1) & (y >> 1) & 1) ^ ((x & 1) & (y >> 2)) ^ ((y & 1) & (x >> 2))
    return (x & y & 1 & (p >> 1)) ^ ((x & 1) & (y >> 1)) ^ ((y & 1) & (x >> 1))


def add(x, y, p):
    return x ^ y ^ (hil(x & 7, y & 7, p) << 3)


def diagclass(entries, p):
    c = 0
    for z in entries:
        c = add(c, code(z, p), p)
    return c


@lru_cache(None)
def planes(k, e):
    """H^k or H^(k-1)+E at p = 2."""
    c = 0
    for _ in range(k - 1 if e else k):
        c = add(c, diagclass((1, -1), 2), 2)
    return add(c, diagclass((2, 6), 2), 2) if e else c


def cap(m):
    return m if m < 24 else 16 + m % 8


@lru_cache(None)
def inner(pp, dims, e, kern, K):
    """Classes of (V_F,V_a,V_b) from a kernel + at most K glued pieces + unimodular rest. pp = 2, 3 (p=3 mod 4) or 5 (p=1 mod 4)."""
    glue = {}
    for (t, u), ee in zip(((0, 1), (0, 2), (1, 2)), e):
        def put(ct, cu, dd, desc):
            d, c = [0] * 3, [0] * 3
            d[t] = d[u] = dd
            c[t], c[u] = ct, cu
            glue.setdefault((tuple(d), tuple(c)), desc)
        if ee < 1:
            continue
        if pp == 2:
            for i in (1, 2):
                if i <= ee - 1:
                    for q in (1, 3, 5, 7):
                        for q2 in ((-q, 4 - q) if i == 1 else (-q,)):
                            put(code(2 ** i * q, 2), code(2 ** i * q2, 2), 1, ('o', t + 1, u + 1, i, q, q2))
            put(diagclass((4, 3), 2), diagclass((-4, -3), 2), 2, ('e', t + 1, u + 1, 1))
        else:
            for s in (0, 1):
                put(1 | s << 1, (1 | s << 1) ^ code(-1, pp), 1, ('o', t + 1, u + 1, 1, s))
    layer = {}
    for ki, (d, c) in enumerate(kern):
        if all(d[t] <= dims[t] for t in range(3)):
            layer.setdefault((d, c), (ki, ()))
    states = dict(layer)
    for _ in range(K):
        new = {}
        for (d, c), (ki, gl) in layer.items():
            for (d2, c2), desc in glue.items():
                d3 = tuple(d[t] + d2[t] for t in range(3))
                if any(d3[t] > dims[t] for t in range(3)):
                    continue
                st = (d3, tuple(add(c[t], c2[t], pp) for t in range(3)))
                if st not in states and st not in new:
                    new[st] = (ki, gl + (desc,))
        states.update(new)
        layer = new
    out = {}
    for (d, c), (ki, gl) in states.items():
        left = [dims[t] - d[t] for t in range(3)]
        if pp == 2 and any(x % 2 for x in left):
            continue
        opts = []
        for t in range(3):
            if left[t] == 0:
                opts.append(((0, c[t]),))
            elif pp == 2:
                opts.append(tuple((f, add(c[t], planes(left[t] // 2, f), 2)) for f in (0, 1)))
            else:
                opts.append(tuple((f, add(c[t], f << 1, pp)) for f in (0, 1)))
        for o in product(*opts):
            key = tuple(x[1] & 7 for x in o)
            h = sum((o[t][1] >> 3) << t for t in range(3))
            out.setdefault(key, {}).setdefault(h, (ki, gl, tuple(x[0] for x in o)))
    return out


def phi(P, m, N, y):
    """Norms of the projections of x for the kernel sum Z_p A_i x: x.x = 1-2(y1+y2+y3), x.A_h x = 2 y_h, x.Jx = 1."""
    f = (1 - 2 * sum(y),) + tuple(2 * z for z in y)
    return [Fr(m[t], N) * sum(Fr(P[t][h] * f[h], P[0][h]) for h in R4) for t in R4]


def kernels(p, n, r, P, m):
    N = n * r
    if N % p:
        return [((0, 0, 0), (0, 0, 0), ('one',))]
    w = vp(N, p)
    res = {}
    if n % p == 0 and r % p == 0:
        for y in (product((0, 1), repeat=3) if p == 2 else ((0, 0, 0),)):
            f = phi(P, m, N, y)
            assert f[0] == Fr(1, N)
            res.setdefault(((1, 1, 1), tuple(code(z, p) for z in f[1:])), ('reg',) + tuple(y))
    else:
        ts = [t for t in (1, 2, 3) if all((P[t][i] - P[0][i]) % p ** w == 0 for i in R4)]
        assert len(ts) == 1
        t = ts[0]
        u0 = 2 ** w - N // 2 ** w if p == 2 else 0
        for s in ((2 ** w * u0, 2 ** w * (u0 + 2 ** (w + 1))) if p == 2 else (-N,)):
            d, c = [0] * 3, [0] * 3
            d[t - 1], c[t - 1] = 1, code(s, p)
            res.setdefault((tuple(d), tuple(c)), ('two', t, s))
    return [(d, c, desc) for (d, c), desc in res.items()]


def expo(P, t, u, p):
    return min(vp(P[t][i] - P[u][i], p) for i in R4 if P[t][i] != P[u][i])


def solve(ps, sets, cod):
    """Searches for D_t and Hasse symbols. Returns (valuations, classes, symbols) or None."""
    vals = [sorted({tuple(d & 1 for d in key) for key in s}) for s in sets]
    for ch in product(*vals):
        reach, keys = {0: ()}, []
        for i in range(len(ps)):
            key = [0, 0, 0]
            for j in range(len(ps)):
                for t in range(3):
                    if ch[j][t]:
                        key[t] ^= cod[j][i]
            key = tuple(key)
            hs = sets[i].get(key)
            if not hs:
                break
            keys.append(key)
            new = {}
            for h0, path in reach.items():
                for h in hs:
                    new.setdefault(h0 ^ h, path + (h,))
            reach = new
        else:
            if 0 in reach:
                return ch, keys, reach[0]
    return None


def nonres(p):
    z = 2
    while pow(z, (p - 1) // 2, p) == 1:
        z += 1
    return z


def find(n, r, P, m, K):
    ps = primes_of(2 * r * n * (P[2][1] - P[3][1]))
    cod = [[code(q, p) for p in ps] for q in ps]
    kers, sets = [], []
    for p in ps:
        ke = kernels(p, n, r, P, m)
        kers.append(ke)
        e = tuple(min(3 if p == 2 else 1, expo(P, t, u, p)) for t, u in ((1, 2), (1, 3), (2, 3)))
        sets.append(inner(2 if p == 2 else (3 if p % 4 == 3 else 5), tuple(cap(x) for x in m[1:]), e,
                          tuple((d, c) for d, c, _ in ke), K))
    got = solve(ps, sets, cod)
    if got is None:
        return None
    ch, keys, hs = got
    D = [1, 1, 1]
    for j, p in enumerate(ps):
        for t in range(3):
            if ch[j][t]:
                D[t] *= p
    loc = {}
    for i, p in enumerate(ps):
        ki, gl, f = sets[i][keys[i]][hs[i]]
        g2 = []
        for g in gl:
            if p != 2:
                s = nonres(p) if g[4] else 1
                g = ('o', g[1], g[2], 1, s, -s)
            g2.append(list(g))
        loc[str(p)] = {'k': list(kers[i][ki][2]), 'g': g2, 'f': list(f)}
    return {'n': n, 'r': r, 'c': (n - 2 - P[2][1] - P[3][1]) // r, 'D': D, 'p': loc}, ps, keys, hs

# ---------------------------------------------------------------- verification of a certificate from scratch
def mul(A, B):
    Bt = list(zip(*B))
    return [[sum(x * y for x, y in zip(row, col) if x and y) for col in Bt] for row in A]


def inv_det(M):
    n = len(M)
    A = [list(map(Fr, row)) + [Fr(i == j) for j in range(n)] for i, row in enumerate(M)]
    det = Fr(1)
    for i in range(n):
        s = next(k for k in range(i, n) if A[k][i])
        if s != i:
            A[i], A[s] = A[s], A[i]
            det = -det
        det *= A[i][i]
        iv = 1 / A[i][i]
        A[i] = [x * iv for x in A[i]]
        for k in range(n):
            if k != i and A[k][i]:
                f = A[k][i]
                A[k] = [x - f * y for x, y in zip(A[k], A[i])]
    return [row[n:] for row in A], det


def pint(x, p):
    return Fr(x).denominator % p != 0


def punit(x, p):
    x = Fr(x)
    return x.denominator % p != 0 and x.numerator % p != 0


def even2(x):
    x = Fr(x)
    return x.denominator % 2 == 1 and x.numerator % 2 == 0


class Bad(Exception):
    pass


def need(ok, msg):
    if not ok:
        raise Bad(msg)


def check_piece(p, P, N, tags, G, Bm, jv):
    d = len(tags)
    for x in range(d):
        for y in range(d):
            need(G[x][y] == G[y][x] and (G[x][y] == 0 or tags[x] == tags[y]), 'the form mixes eigenspaces')
    Bi, _ = inv_det(Bm)
    Gr = mul(mul(Bm, G), [list(z) for z in zip(*Bm)])
    need(all(pint(z, p) for row in Gr for z in row), 'Gram matrix not integral')
    need(punit(inv_det(Gr)[1], p), 'not unimodular')
    for i in R4:
        M = mul([[Bm[x][y] * P[tags[y]][i] for y in range(d)] for x in range(d)], Bi)
        need(all(pint(z, p) for row in M for z in row), 'lattice not stable under A_%d' % i)
        MG = mul(M, Gr)
        need(all(MG[x][y] == MG[y][x] for x in range(d) for y in range(d)), 'A_%d not self-adjoint' % i)
        if p == 2 and i >= 1:
            need(all(even2(MG[x][x]) for x in range(d)), 'x.A_%d x is odd' % i)
    bj = [Fr(0)] * d
    if 0 in tags:
        need(all(jv[y] == 0 or tags[y] == 0 for y in range(d)), 'j not in V_0')
        need(mul(mul([jv], G), [[z] for z in jv])[0][0] == N, 'j.j')
        co = mul([jv], Bi)[0]
        need(all(pint(z, p) for z in co) and any(punit(z, p) for z in co), 'j not primitive')
        bj = [z[0] for z in mul(mul(Bm, G), [[z] for z in jv])]
    for x in range(d):
        for y in range(d):
            need(Bm[x][y] * sum(P[tags[y]]) == (bj[x] * jv[y] if 0 in tags else 0), 'sum of the A_i')
        if p == 2:
            need(even2(Gr[x][x] - bj[x]), 'x.x and x.j differ mod 2')


def diagonal(M):
    """Diagonal form over Q (Gram-Schmidt)."""
    M = [list(map(Fr, row)) for row in M]
    out = []
    while M:
        n = len(M)
        i = next((i for i in range(n) if M[i][i]), None)
        if i is None:
            i, j = next((i, j) for i in range(n) for j in range(n) if M[i][j])
            for k in range(n):
                M[i][k] += M[j][k]
            for k in range(n):
                M[k][i] += M[k][j]
        piv = M[i][i]
        out.append(piv)
        M = [[M[x][y] - M[x][i] * M[i][y] / piv for y in range(n) if y != i] for x in range(n) if x != i]
    return out


def legendre(u, p):
    return 1 if pow(u, (p - 1) // 2, p) == 1 else -1


def hilbert(a, b, p):
    """Hilbert symbol by the formula in Serre's book, on the numbers themselves."""
    a, b = Fr(a), Fr(b)
    a, b = a.numerator * a.denominator, b.numerator * b.denominator
    al, be = vp(a, p), vp(b, p)
    u, v = a // p ** al, b // p ** be
    if p == 2:
        e = (u - 1) // 2 * ((v - 1) // 2) + al * ((v * v - 1) // 8) + be * ((u * u - 1) // 8)
        return -1 if e % 2 else 1
    s = -1 if al * be * ((p - 1) // 2) % 2 else 1
    if be % 2:
        s *= legendre(u, p)
    if al % 2:
        s *= legendre(v, p)
    return s


def local_square(x, p):
    x = Fr(x)
    y = x.numerator * x.denominator
    v = vp(y, p)
    u = y // p ** v
    return v % 2 == 0 and (u % 8 == 1 if p == 2 else legendre(u, p) == 1)


def hasse(entries, p):
    s, d = 1, Fr(1)
    for z in entries:
        s *= hilbert(d, z, p)
        d *= z
    return s, d


def verify(n, r, c, cert, literal=False):
    P, m = cover(n, r, c)
    N = n * r
    need(min(m) > 0, 'multiplicities')
    pn = pnumbers(P, m, N)
    for t in R4:
        need(sum(P[t]) == (N if t == 0 else 0), 'row sum of P')
        for i in R4:
            for j in R4:
                need(P[t][i] * P[t][j] == sum(pn[i][j][h] * P[t][h] for h in R4), 'products A_i A_j')
    det = abs(inv_det(P)[1])
    need(det == r * r * n * (P[2][1] - P[3][1]), 'det P')
    ps = primes_of(2 * int(det))
    need(sorted(map(int, cert['p'])) == ps, 'list of primes')
    D = cert['D']
    for z in D:
        need(z > 0 and all(q in ps for q in primes_of(z)) and all(z % (q * q) for q in ps), 'D not square-free')
    w = N * D[0] * D[1] * D[2]
    need(isqrt(w) ** 2 == w, 'N D_F D_a D_b not a square')
    sign = [1, 1, 1]
    for p in ps:
        loc = cert['p'][str(p)]
        pieces = []
        k = loc['k']
        if k[0] == 'one':
            pieces.append(([0], [[Fr(N)]], [[Fr(1)]], [Fr(1)]))
        elif k[0] == 'two':
            q = Fr(1, p ** vp(N, p))
            pieces.append(([0, k[1]], [[Fr(N), 0], [0, Fr(k[2])]], [[Fr(1), Fr(0)], [q, q]], [Fr(1), Fr(0)]))
        else:
            f = phi(P, m, N, k[1:])
            pieces.append(([0, 1, 2, 3], [[f[x] if x == y else Fr(0) for y in R4] for x in R4],
                           [[Fr(P[t][i]) for t in R4] for i in R4], [Fr(N), Fr(0), Fr(0), Fr(0)]))
        for g in loc['g']:
            t, u, i = g[1:4]
            q = Fr(1, p ** i)
            if g[0] == 'o':
                pieces.append(([t, u], [[Fr(p ** i * g[4]), 0], [0, Fr(p ** i * g[5])]], [[Fr(1), Fr(0)], [q, q]], None))
            else:
                need(p == 2, 'even glue at odd p')
                s = Fr(2 ** i)
                E = [[2 * s, s], [s, 2 * s]]
                Z = [Fr(0)] * 2
                G = [E[0] + Z, E[1] + Z, Z + [-x for x in E[0]], Z + [-x for x in E[1]]]
                pieces.append(([t, t, u, u], G, [[Fr(1), 0, 0, 0], [0, Fr(1), 0, 0], [q, 0, q, 0], [0, q, 0, q]], None))
        used, diag = [0] * 4, [[], [], [], []]
        for tags, G, Bm, jv in pieces:
            check_piece(p, P, N, tags, G, Bm, jv)
            for t in set(tags):
                ix = [x for x, tt in enumerate(tags) if tt == t]
                used[t] += len(ix)
                diag[t] += diagonal([[G[x][y] for y in ix] for x in ix])
        need(used[0] == 1, 'exactly one kernel')
        for t in (1, 2, 3):
            left = m[t] - used[t]
            fl = loc['f'][t - 1]
            need(left >= 0 and (left > 0 or not fl), 'dimension of V_%d' % t)
            hyp = 0
            if p == 2:
                need(left % 2 == 0, 'odd rest')
                hyp = left // 2
                one = [[Fr(1), Fr(0)], [Fr(0), Fr(1)]]
                if hyp:
                    check_piece(2, P, N, [t, t], [[Fr(0), Fr(1)], [Fr(1), Fr(0)]], one, None)
                if fl:
                    hyp -= 1
                    Em = [[Fr(2), Fr(1)], [Fr(1), Fr(2)]]
                    check_piece(2, P, N, [t, t], Em, one, None)
                    diag[t] += diagonal(Em)
            elif fl:
                diag[t].append(Fr(nonres(p)))
            s1, d1 = hasse(diag[t], p)
            s2, d2 = (hilbert(-1, -1, p) if hyp * (hyp - 1) // 2 % 2 else 1), Fr(-1) ** hyp
            s, d = s1 * s2 * hilbert(d1, d2, p), d1 * d2
            if literal:
                rest = [Fr(1), Fr(-1)] * hyp if p == 2 else [Fr(1)] * (left - (1 if fl else 0))
                need(len(diag[t]) + len(rest) == m[t] and hasse(diag[t] + rest, p) == (s, d), 'direct recount of the diagonal form')
            need(local_square(d * D[t - 1], p), 'determinant of V_%d at %d' % (t, p))
            sign[t - 1] *= s
    need(sign == [1, 1, 1], 'product formula')
    return True

# ---------------------------------------------------------------- necessary conditions
@lru_cache(None)
def U2(m):
    """{norm of a characteristic vector mod 8: classes} of unimodular Z_2-lattices of rank m (even and odd)."""
    if m == 0:
        return {0: {0}}
    out = {}
    for o, cl in U2(m - 1).items():
        for u in (1, 3, 5, 7):
            out.setdefault((o + u) % 8, set()).update(add(c, code(u, 2), 2) for c in cl)
    if m >= 2:
        for o, cl in U2(m - 2).items():
            for pl in (planes(1, 0), planes(1, 1)):
                out.setdefault(o, set()).update(add(c, pl, 2) for c in cl)
    return out


class Outer:
    """Necessary conditions at p: (a) each block of rows that agree mod p carries a unimodular lattice of the right parity;
    (b) at p = 2 each sum of idempotents satisfies Lemma 2 of the note."""
    def __init__(self, p, P, m, N):
        self.p, self.P, self.m, self.N = p, P, m, N
        bl = {}
        for t in R4:
            bl.setdefault(tuple(x % p for x in P[t]), []).append(t)
        self.blocks = list(bl.values())
        self.sums = []
        if p == 2:
            k = P[0]
            for mask in range(1, 15):
                S = [t for t in R4 if mask >> t & 1]
                e = [Fr(sum(m[t] * P[t][i] for t in S), N * k[i]) for i in R4]
                L = 1
                for x in e:
                    L = L * x.denominator // gcd(L, x.denominator)
                g = 0
                for x in e:
                    g = gcd(g, int(x * L))
                F = Fr(L, g)
                g0 = int(e[0] * F)
                T, M = (N, 3) if g0 % 2 else ((0, 3) if 0 not in S else (0, 2))
                f = vp(F.numerator, 2) - vp(F.denominator, 2)
                if f > M - 2:
                    continue
                mod = min(8, 2 ** (M - f))
                tau = T / F
                mS = sum(m[t] for t in S)
                allowed = set()
                if tau.denominator % 2:
                    tt = tau.numerator * pow(tau.denominator, -1, 8) % 8
                    for o, cl in U2(cap(mS)).items():
                        if (o - tt) % mod == 0:
                            allowed |= cl
                self.sums.append((S, code(F, 2), mS, allowed))

    def real(self, t, c):
        if self.m[t] == 1:
            return c >> 3 == 0
        if self.m[t] == 2 and c & 7 == code(-1, self.p):
            return c >> 3 == 0
        return True

    def ok(self, cls):
        p, N = self.p, self.N
        full = (code(N, p),) + tuple(cls)
        for t in (1, 2, 3):
            if not self.real(t, full[t]):
                return False
        for B in self.blocks:
            c = 0
            for t in B:
                c = add(c, full[t], p)
            mB = sum(self.m[t] for t in B)
            if p != 2:
                if c & 1 or c >> 3:
                    return False
            elif 0 in B:
                if c not in U2(cap(mB)).get(N % 8, ()):
                    return False
            elif mB % 2 or c not in (planes(cap(mB) // 2, 0), planes(cap(mB) // 2, 1)):
                return False
        for S, cF, mS, allowed in self.sums:
            c = 0
            for t in S:
                c = add(c, full[t], 2)
            D, h = c & 7, c >> 3
            if mS * (mS - 1) // 2 % 2:
                h ^= hil(cF, cF, 2)
            if (mS - 1) % 2:
                h ^= hil(cF, D, 2)
            if mS % 2:
                D ^= cF
            if D | h << 3 not in allowed:
                return False
        return True

    def table(self):
        cl = [D | h << 3 for D in range(8 if self.p == 2 else 4) for h in (0, 1)]
        out = {}
        for c in product(cl, repeat=3):
            if self.ok(c):
                out.setdefault(tuple(x & 7 for x in c), set()).add(sum((c[t] >> 3) << t for t in range(3)))
        return out


def excluded(n, r, P, m):
    ps = primes_of(2 * r * n * (P[2][1] - P[3][1]))
    cod = [[code(q, p) for p in ps] for q in ps]
    sets = [Outer(p, P, m, n * r).table() for p in ps]
    return solve(ps, sets, cod) is None

# ---------------------------------------------------------------- the theorems
def two_coprime_squares(x):
    return x % 4 != 0 and all(p == 2 or p % 4 == 1 for p in primes_of(x))


def blocked(n, r, a, b):
    """The z in {a, b} for which Theorem 1 excludes (n, r, c)."""
    out = []
    for z, y in ((a, b), (b, a)):
        if not (two_coprime_squares(a - b) and two_coprime_squares(gcd(z + 1, r))):
            continue
        if r % 2 == 0 and n % 8 == 6:
            out.append(z)
        elif n % 2 and r % 2 == 0 and z % 2 == 0 and abs(y) % 4 == 3:
            out.append(z)
        elif n % 2 and r % 4 == 2 and z % 2 and (r // 2 - (-1) ** (y // 2)) % 4:
            out.append(z)
        elif n % 2 and r % 4 == 3 and (y % 2 == 0 if (a - b) % 2 else y % 4 == 0):
            out.append(z)
    return out


def decide(n, r, c, P, m):
    """1: certificate found and verified; 0: necessary conditions contradict each other; None: undecided."""
    for K in range(5):
        got = find(n, r, P, m, K)
        if got:
            verify(n, r, c, got[0], literal=n * r <= 400)
            inside = all(Outer(p, P, m, n * r).ok(tuple(key[t] | (h >> t & 1) << 3 for t in range(3)))
                         for p, key, h in zip(*got[1:]))
            assert inside, 'a verified lattice violates a necessary condition'
            return 1, got[0]
        if K == 2 and excluded(n, r, P, m):
            return 0, None
    return None, None


def random_sets(want, bound, seed):
    """Random admissible sets with a, |b| <= bound."""
    rnd = random.Random(seed)
    while want:
        a, be = rnd.randint(1, bound), rnd.randint(2, bound)
        n, rc = a * be + 1, a * be - 1 - a + be
        if rc < 4:
            continue
        ok = [r for d in range(1, isqrt(rc) + 1) if rc % d == 0 for r in {d, rc // d}
              if r >= 2 and n * (r - 1) * a % (a + be) == 0 and n - 2 - rc + rc // r >= 0
              and not (n % 2 == 0 and r % 2 == 0 and rc // r % 2)]
        if not ok:
            continue
        r = rnd.choice(sorted(ok))
        if blocked(n, r, a, -be) or rnd.random() < 0.25:
            want -= 1
            yield (n, r, rc // r) + cover(n, r, rc // r)


def known(nmax):
    """Covers that exist: K_{n,n} minus a perfect matching; Mathon, n = q+1, q a square; Thas-Somma and quotients, n = q^(2d)."""
    out = set((n, 2, n - 2) for n in range(4, nmax + 1))
    for q in range(4, nmax + 1):
        pr = primes_of(q)
        if len(pr) != 1 or isqrt(q) ** 2 != q:
            continue
        for r in range(2, q):
            if (q - 1) % r == 0 and (q % 2 == 0 or (q - 1) // r % 2 == 0) and q + 1 <= nmax:
                out.add((q + 1, r, (q - 1) // r))
        for i in range(1, vp(q, pr[0]) // 2 + 1):
            out.add((q, pr[0] ** i, q // pr[0] ** i))
    return out


def families():
    one = lambda x: all(p % 4 == 1 for p in primes_of(x))
    yield 'A', [(q * q, 3, (q * q - 4) // 3) for q in range(5, 1200, 2) if q % 3 == 2 and one(q)]
    yield 'B', [(4 * c * c + 2 * c - 1, 4 * c + 2, c) for c in range(3, 400) if one(4 * c + 1)]
    yield 'C', [(6 * q * q - q, 6, q * q) for q in range(2, 400) if (q % 2 and one(q)) or (q % 4 == 2 and one(q // 2))]
    yield 'D', [(s * s, r, (s * s - 4) // r) for s in range(3, 500, 2) if one(s) for r in range(3, 200, 2)
                if (s * s - 4) % r == 0 and gcd(r, s - 2) % 4 == 3 and one(r // gcd(r, s - 2))]


def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 1300
    rnd, good = random.Random(2), True
    for _ in range(3000):                                       # Hilbert symbols: two implementations and reciprocity
        x, y = (Fr(rnd.randint(1, 400), rnd.randint(1, 60)) * rnd.choice((1, -1)) for _ in range(2))
        s = -1 if x < 0 and y < 0 else 1
        for p in set(primes_of(2 * x.numerator * x.denominator * y.numerator * y.denominator)):
            h = hilbert(x, y, p)
            assert h == (-1) ** hil(code(x, p), code(y, p), p)
            s *= h
        assert s == 1
    print('Hilbert symbols: ok', flush=True)

    def run(name, sets, results=None, spoil=0.0):
        nonlocal good
        t0, cnt, bad, mut = time.time(), {1: 0, 0: 0, None: 0}, 0, [0, 0]
        for n, r, c, P, m in sets:
            ans, cert = decide(n, r, c, P, m)
            cnt[ans] += 1
            bad += ans is None or (ans == 0) != bool(blocked(n, r, P[2][1], P[3][1]))
            if results is not None:
                results[n, r, c] = ans
            if cert and rnd.random() < spoil:                   # a corrupted certificate has to be rejected
                cc = json.loads(json.dumps(cert))
                cc['p'][rnd.choice(list(cc['p']))]['f'][rnd.randrange(3)] ^= 1
                mut[0] += 1
                try:
                    verify(n, r, c, cc)
                except Bad:
                    mut[1] += 1
        good &= bad == 0 and mut[0] == mut[1]
        print('%s: %d sets, lattice built and verified %d, excluded %d, undecided %d, disagreements with the theorems %d (%.0f s)%s'
              % (name, sum(cnt.values()), cnt[1], cnt[0], cnt[None], bad, time.time() - t0,
                 '; corrupted certificates rejected %d of %d' % (mut[1], mut[0]) if spoil else ''), flush=True)
        return cnt

    res = {}
    cnt = run('usual conditions, n <= %d' % nmax, rows(nmax), res, 0.05)
    if nmax >= 1300:
        low = [v for (n, _, _), v in res.items() if n <= 1300]
        print('   of these n <= 1300: %d sets, %d excluded' % (len(low), low.count(0)))
        good &= (len(low), low.count(0)) == (5938, 101)
    kn = known(nmax)
    miss = [x for x in kn if res.get(x) != 1]
    good &= not miss
    print('covers known to exist, n <= %d: %d, not built: %d' % (nmax, len(kn), len(miss)), flush=True)
    run('all admissible, n <= 208', rows(208, full=False))
    run('random admissible, a, |b| <= 300', random_sets(300, 300, 1))
    tot = 0
    for name, L in families():
        x = sum(bool(blocked(n, r, *(lambda P: (P[2][1], P[3][1]))(cover(n, r, c)[0]))) for n, r, c in L)
        good &= x == len(L)
        tot += len(L)
    print('known infinite families A-D: %d members, all excluded by Theorem 1: %s' % (tot, good))
    print('TWO SQUARES', 'PASSED' if good else 'FAILED')
    return 0 if good else 1


if __name__ == '__main__':
    sys.exit(main())
