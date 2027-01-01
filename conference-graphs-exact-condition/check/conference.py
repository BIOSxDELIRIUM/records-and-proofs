"""Checks for the note "Conference graphs and sums of two squares: the classical condition is exact".
Exact arithmetic, standard library only.   python3 conference.py

F = Q(sqrt v).  Elements of F are pairs (a, b) = a + b*s with s = sqrt(v), a, b rational."""
from fractions import Fraction as Q
from math import isqrt, prod
import sys, time

def primes(n):
    out = []; p = 2; n = abs(n)
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0: n //= p
        p += 1
    return out + ([n] if n > 1 else [])
def val(n, p):
    n = Q(n); a, b = n.numerator, n.denominator; c = 0
    while a % p == 0: a //= p; c += 1
    while b % p == 0: b //= p; c -= 1
    return c
def legendre(a, p):
    a %= p; return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)
def two_squares(n):
    return next(((b, c) for b in range(0, isqrt(n) + 1, 2) for c in [isqrt(n - b * b)] if b * b + c * c == n), None)
def squarefree_part(v):
    c = prod(p ** (val(v, p) // 2) for p in primes(v)); return v // (c * c), c

# ---------------------------------------------------------------- 2-adic completions of F
K = 24                                             # precision 2^K
def sqrt2(v):
    """a square root of v = 1 (mod 8) in Z_2 modulo 2^K"""
    x = 1
    for k in range(3, K + 3):
        if (x * x - v) % 2 ** k: x += 2 ** (k - 2)
    assert (x * x - v) % 2 ** K == 0; return x
class Split:
    """F at one of the two places over 2 when v = 1 mod 8: Q_2, s -> sign * sqrt(v)"""
    def __init__(self, v, sign): self.s = sign * sqrt2(v)
    def cls(self, x):
        d = x[0].denominator * x[1].denominator; n = int(x[0] * d) + int(x[1] * d) * self.s; e = val(n % 2 ** K, 2) - val(d, 2)
        u = (n // 2 ** val(n % 2 ** K, 2)) * pow(d // 2 ** val(d, 2), -1, 8) % 8; return e % 2, u
    def hilbert(self, x, y):
        (a, u), (b, w) = self.cls(x), self.cls(y)
        return -1 if ((u - 1) // 2 * ((w - 1) // 2) + a * ((w * w - 1) // 8) + b * ((u * u - 1) // 8)) % 2 else 1
    def unit_type(self, x):
        """x = 1 (type H) or 5 (type E) modulo squares, else None"""
        e, u = self.cls(x); return {(0, 1): 'H', (0, 5): 'E'}.get((e, u))
class Inert:
    """F at the place over 2 when v = 5 mod 8: the unramified quadratic extension of Q_2; elements a + b*w, w = (1+s)/2"""
    M = 8
    def __init__(self, v): self.mu = (v - 1) // 4; self.sq = {self.mul(x, x) for x in self.units()}
    def mul(self, x, y, M=None):                   # w^2 = w + mu
        M = M or self.M; a, b = x; c, d = y; return ((a * c + b * d * self.mu) % M, (a * d + b * c + b * d) % M)
    def units(self): return [(a, b) for a in range(self.M) for b in range(self.M) if a % 2 or b % 2]
    def cls(self, x):
        a, b = x[0] - x[1], 2 * x[1]; e = min(val(a, 2) if a else 99, val(b, 2) if b else 99); a, b = a / Q(2) ** e, b / Q(2) ** e
        f = lambda t: t.numerator * pow(t.denominator, -1, self.M) % self.M; return e % 2, (f(a), f(b))
    def is_square_unit(self, u): return u in self.sq
    def unit_type(self, x):
        e, u = self.cls(x)
        if e: return None
        if u in self.sq: return 'H'
        # E: u times (1 - 4 rho) is a square, where 1 - 4 rho = 1 + 4w (w has trace 1 modulo 2)
        return 'E' if self.mul(u, (5, 4)) in self.sq or self.mul(u, (1, 4)) in self.sq else None
    def hilbert(self, x, y):
        """solve z^2 = x X^2 + y Y^2 by search modulo 32"""
        key = (self.cls(x), self.cls(y))
        if not hasattr(self, 'memo'): self.memo = {}
        if key in self.memo: return self.memo[key]
        M = 32; (e, u), (f, w) = key; A = tuple(t * 2 ** e % M for t in u); B = tuple(t * 2 ** f % M for t in w)
        R = [(a, b) for a in range(8) for b in range(8)]; S = {}
        for a in range(M):
            for b in range(M): S.setdefault(self.mul((a, b), (a, b), M), (a, b))
        ok = False
        for X in R:
            x2 = self.mul(A, self.mul(X, X, M), M)
            for Y in R:
                if not any(t % 2 for t in X + Y) : continue
                y2 = self.mul(B, self.mul(Y, Y, M), M); t = ((x2[0] + y2[0]) % M, (x2[1] + y2[1]) % M)
                if t in S: ok = True; break
            if ok: break
        self.memo[key] = 1 if ok else -1; return self.memo[key]

def places2(v): return [Split(v, 1), Split(v, -1)] if v % 8 == 1 else [Inert(v)]

def theorem(v):
    """the construction of Section 3 for a non-square v = 1 (mod 4) that is a sum of two squares"""
    mu = (v - 1) // 4; m = 2 * mu; v1, c = squarefree_part(v); B, C = two_squares(v1); assert C % 2
    # delta = v1 + B sqrt(v1) = v1 + (B/c) s
    d = (Q(v1), Q(B, c)); assert d[0] ** 2 > v * d[1] ** 2                                    # totally positive
    n = d[0] ** 2 - v * d[1] ** 2; assert n == v1 * C * C
    sign = (-1) ** mu; h = 1
    for P in places2(v1):
        x = (sign * Q(v1), Q(sign * B)); t = P.unit_type(x); assert t in ('H', 'E')             # an even unimodular form exists
        one = (Q(1), Q(0)); two = (Q(2), Q(0)); neg = (Q(-1), Q(0)); D = [one, neg] * (mu - 1)
        rho = (Q(2), Q(0)), None
        last = [one, neg] if t == 'H' else [two, tuple(-2 * y for y in x)]                       # det E = -(1 - 4 rho), up to squares
        assert P.hilbert(neg, neg) == (-1 if v1 % 8 == 1 else 1)
        D += last; hp = 1; pr = one
        for y in D:
            hp *= P.hilbert(pr, y); pr = (pr[0] * y[0] + v1 * pr[1] * y[1], pr[0] * y[1] + pr[1] * y[0]); pr = reduce2(pr, P)
        h *= hp
    for p in primes(v1): assert p % 4 == 1 and B % p; h *= legendre(-2, p)                     # Hasse symbols at the ramified places
    assert h == 1, v
    return True
def reduce2(x, P):
    """a small representative of the class of x modulo squares at the place P"""
    e, u = P.cls(x)
    if isinstance(P, Split): return (Q(2 ** e * u), Q(0))
    a, b = u; return (Q(2 ** e) * (a + Q(b, 2)), Q(2 ** e) * Q(b, 2))

# ---------------------------------------------------------------- local lattices over Z_p as integral matrices
def mul(A, B): return [[sum(a * b for a, b in zip(r, c)) for c in zip(*B)] for r in A]
def det(M):
    M = [list(map(Q, r)) for r in M]; n = len(M); d = Q(1)
    for i in range(n):
        t = next((t for t in range(i, n) if M[t][i]), None)
        if t is None: return Q(0)
        if t != i: M[i], M[t] = M[t], M[i]; d = -d
        d *= M[i][i]
        for t in range(i + 1, n):
            f = M[t][i] / M[i][i]
            if f: M[t] = [x - f * y for x, y in zip(M[t], M[i])]
    return d
def check(G, A, j, v, p):
    n = len(G); R = range(n); mu = (v - 1) // 4; w = [sum(G[a][b] * j[b] for b in R) for a in R]
    G = [list(map(Q, r)) for r in G]; A = [list(map(Q, r)) for r in A]
    assert all(x.denominator % p for M in (G, A) for r in M for x in r) and val(det(G), p) == 0
    GA = mul(G, A); assert all(GA[a][b] == GA[b][a] for a in R for b in R)
    X = mul(A, A); assert all(X[a][b] + A[a][b] - (mu if a == b else 0) == mu * j[a] * w[b] for a in R for b in R)
    if any(j): assert [sum(A[a][b] * j[b] for b in R) for a in R] == [2 * mu * x for x in j] and sum(a * b for a, b in zip(j, w)) == v
    if p == 2: assert all((G[a][a] - w[a]).numerator % 2 == 0 and GA[a][a].numerator % 2 == 0 for a in R)
def tr_block(form, basis, v, p):
    """an O-lattice with symmetric F-form `form` (matrix over F) as a Z_p-lattice: basis of O over Z_p, x.y = Tr form"""
    fm = lambda x, y: (x[0] * y[0] + v * x[1] * y[1], x[0] * y[1] + x[1] * y[0]); n = len(form); N = 2 * n
    E = [(i, b) for i in range(n) for b in basis]; G = [[2 * fm(fm(x[1], y[1]), form[x[0]][y[0]])[0] for y in E] for x in E]
    al = (Q(-1, 2), Q(1, 2)); b1, b2 = basis; D = b1[0] * b2[1] - b1[1] * b2[0]; A = [[Q(0)] * N for _ in range(N)]
    for t, (i, b) in enumerate(E):
        z = fm(al, b); A[2 * i][t] = (z[0] * b2[1] - z[1] * b2[0]) / D; A[2 * i + 1][t] = (b1[0] * z[1] - b1[1] * z[0]) / D
    check(G, A, [0] * N, v, p)
def local_lattices(v):
    mu = (v - 1) // 4; k = 2 * mu; v1, c = squarefree_part(v); O = lambda a, b=0: (Q(a), Q(b))
    check([[v]], [[k]], [1], v, 2); w = (Q(1, 2), Q(1, 2)); z = (Q(0), Q(0))
    tr_block([[z, O(1)], [O(1), z]], [O(1), w], v, 2)                                           # H
    tr_block([[O(2), O(1)], [O(1), (2 * w[0], 2 * w[1])]], [O(1), w], v, 2) if v % 8 == 5 else tr_block([[O(2), O(1)], [O(1), O(2)]], [O(1), w], v, 2)   # E
    for p in primes(v):
        check([[v, 1, k], [1, 0, 0], [k, 0, mu]], [[k, 0, mu], [0, 0, mu], [0, 1, -1]], [1, 0, 0], v, p)      # the core, rank 3
        s1 = O(0, Q(1, c)); inv = O(0, Q(1, c * v1))                                            # sqrt(v1) and its inverse
        nr = next(x for x in range(2, p) if legendre(x, p) == -1)
        if v1 % p == 0:
            for e in (1, nr): tr_block([[(Q(0), e * inv[1])]], [O(1), s1], v, p)
        else:
            for e in range(p):                                                                   # units of the maximal order, all residues if p is small
                u = O(e, Q(1, c)) if e else O(1)
                if val(u[0] ** 2 - v * u[1] ** 2, p) == 0: tr_block([[u]], [O(1), s1], v, p)
                if e > 6: break

# ---------------------------------------------------------------- real graphs: Paley graphs
def paley(q):
    """local invariants of the F-form of the Paley graph on q vertices (q prime) against the formulas of Section 2"""
    v = q; mu = (v - 1) // 4; S = {x * x % q for x in range(1, q)}; F0 = Q(0)
    fm = lambda x, y: (x[0] * y[0] + v * x[1] * y[1], x[0] * y[1] + x[1] * y[0]); inv = lambda x: (lambda n: (x[0] / n, -x[1] / n))(x[0] ** 2 - v * x[1] ** 2)
    sub = lambda x, y: (x[0] - y[0], x[1] - y[1])
    # projection of e_i - e_0 to the eigenspace (-1+s)/2 over F: B(x, y) = x . P y with P = (S0 + s)/(2 s), S0 = 2A + 1 - J
    chi = lambda t: 0 if t % q == 0 else (1 if t % q in S else -1)
    P = lambda a, b: (Q(1 if a == b else 0, 2), Q(chi(a - b), 2 * v))                            # (1/2)(I + S0 / s), S0 = Seidel matrix of sign chi
    def B(i, j):
        r = (F0, F0)
        for a, x in ((i, 1), (0, -1)):
            for b, y in ((j, 1), (0, -1)): t = P(a, b); r = (r[0] + x * y * t[0], r[1] + x * y * t[1])
        return r
    n = q - 1; G = [[B(i, j) for j in range(1, q)] for i in range(1, q)]; D = []; rows = list(range(n))
    while G and len(D) < 2 * mu:
        i = next((i for i in range(len(G)) if G[i][i] != (0, 0)), None)
        if i is None:
            i, j = next((i, j) for i in range(len(G)) for j in range(len(G)) if G[i][j] != (0, 0))
            for c in range(len(G)): G[i][c] = (G[i][c][0] + G[j][c][0], G[i][c][1] + G[j][c][1])
            for c in range(len(G)): G[c][i] = (G[c][i][0] + G[c][j][0], G[c][i][1] + G[c][j][1])
        d = G[i][i]; D.append(d); di = inv(d); R = [t for t in range(len(G)) if t != i]
        G = [[sub(G[a][b], fm(fm(G[a][i], G[i][b]), di)) for b in R] for a in R]
    assert len(D) == 2 * mu and all(x == (0, 0) for r in G for x in r)
    assert all(d[0] > 0 and d[0] ** 2 > v * d[1] ** 2 for d in D)
    pr = (Q(1), F0); tot = 1
    for d in D: pr = fm(pr, d)
    nn = pr[0] ** 2 - v * pr[1] ** 2; x = nn / v; assert isqrt(x.numerator) ** 2 == x.numerator and isqrt(x.denominator) ** 2 == x.denominator      # N(delta) = v * square
    res = []
    for Pl in places2(v):
        h = 1; a = (Q(1), F0)
        for d in D: h *= Pl.hilbert(a, d); a = reduce2(fm(a, d), Pl)
        t = Pl.unit_type(tuple((-1) ** mu * y for y in pr)); assert t in ('H', 'E'); res.append((t, h)); tot *= h
    # the ramified place: class of x = s^e * u, residue of u in F_q
    def cl(x):
        e = val(x[0] ** 2 - v * x[1] ** 2, q); y = x
        for _ in range(abs(e)): y = (y[1], y[0] / v) if e > 0 else (y[1] * v, y[0])
        return e % 2, y[0].numerator * pow(y[0].denominator, -1, q) % q
    def hr(x, y):
        (a, u), (b, w) = cl(x), cl(y); r = legendre(-1, q) if a and b else 1
        return r * (legendre(u, q) if b else 1) * (legendre(w, q) if a else 1)
    h = 1; a = (Q(1), F0)
    for d in D: h *= hr(a, d); a = fm(a, d)
    assert h == legendre(2, q) and tot * h == 1
    assert (v % 8 == 1 and res[0][0] == res[1][0]) or (v % 8 == 5 and res == [('E', -1)])
    return res, h

def main():
    t0 = time.time(); S = [v for v in range(13, 1301, 4) if isqrt(v) ** 2 != v]
    good = [v for v in S if two_squares(v)]; bad = [v for v in S if not two_squares(v)]
    for v in S: assert bool(two_squares(v)) == all(val(v, p) % 2 == 0 for p in primes(v) if p % 4 == 3)
    for v in good: theorem(v)
    print(f'ok   conference parameters with 13 <= v <= 1300, v not a square: {len(good)} sums of two squares, determinant and product formula as in Section 3; {len(bad)} others')
    for v in good[::7] + [65, 85, 117, 325, 333, 425, 637, 1225 + 100]:
        if two_squares(v) and isqrt(v) ** 2 != v: local_lattices(v)
    print('ok   local lattices as explicit matrices for a sample of v, also with square factors')
    for q in (13, 17, 29, 37, 41): r = paley(q); print(f'ok   Paley graph on {q} vertices: types and Hasse symbols at 2: {r[0]}, at {q}: {r[1]}')
    print('CONFERENCE PASSED (%.0f s)' % (time.time() - t0))
if __name__ == '__main__': main()
