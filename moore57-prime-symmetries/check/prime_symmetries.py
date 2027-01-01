"""Checks for the note "Prime symmetries that arithmetic cannot exclude".  Exact arithmetic, standard library only.

  python3 prime_symmetries.py
Part 1: Theorem 1 for open parameter sets of Brouwer's table and primes p | v: lattices with a free symmetry of order p
exist exactly when the criterion holds.  Part 2: Theorem 2, the six primes for the missing Moore graph."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import isqrt, prod
from collections import Counter
import os, sys, time

def primes(n):
    n = abs(n); out = []; p = 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0: n //= p
        p += 1
    return out + ([n] if n > 1 else [])
def val(n, p):
    c = 0
    while n % p == 0: n //= p; c += 1
    return c
def order(q, p):
    x = q % p; n = 1
    while x != 1: x = x * q % p; n += 1
    return n
def eigen(v, k, l, m):
    D = (l - m) ** 2 + 4 * (k - m); q = isqrt(D)
    if q * q != D or q == 0: return None
    r, s = ((l - m) + q) // 2, ((l - m) - q) // 2
    num = -k - s * (v - 1)
    if num % (r - s): return None
    f = num // (r - s); g = v - 1 - f
    return (r, s, f, g) if f > 0 and g > 0 else None
def legendre(a, p):
    a %= p; return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)

# ------------------------------------------------------------ quadratic forms over Q_p: (rank, det class, Hasse)
def vp(x, p):
    x = Q(x); return val(abs(x.numerator), p) - val(x.denominator, p)
def unit(x, p):
    x = Q(x) / Q(p) ** vp(x, p); M = 8 if p == 2 else p; return x.numerator * pow(x.denominator, -1, M) % M
def leg(u, p): return 1 if pow(u, (p - 1) // 2, p) == 1 else -1
@lru_cache(None)
def nonres(p): return next(x for x in range(2, p) if leg(x, p) == -1)
def rep(x, p):
    a = vp(x, p) % 2; u = unit(x, p)
    return 2 ** a * u if p == 2 else p ** a * (1 if leg(u, p) == 1 else nonres(p))
@lru_cache(None)
def hilbert(a, b, p):
    al, be = vp(a, p), vp(b, p); u, w = unit(a, p), unit(b, p)
    if p == 2: return -1 if ((u - 1) // 2 * ((w - 1) // 2) + al * ((w * w - 1) // 8) + be * ((u * u - 1) // 8)) % 2 else 1
    r = -1 if al % 2 and be % 2 and p % 4 == 3 else 1
    return r * (leg(u, p) if be % 2 else 1) * (leg(w, p) if al % 2 else 1)
def plus(F, G, p): return (F[0] + G[0], rep(F[1] * G[1], p), F[2] * G[2] * hilbert(F[1], G[1], p))
def form(D, p):
    F = (0, 1, 1)
    for c in D: F = plus(F, (1, rep(c, p), 1), p)
    return F
@lru_cache(None)
def times(F, n, p):
    if n == 0: return (0, 1, 1)
    h = times(F, n // 2, p); h = plus(h, h, p)
    return plus(h, F, p) if n % 2 else h

# ------------------------------------------------------------ small exact linear algebra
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
def kernel(M):
    M = [list(map(Q, r)) for r in M]; n = len(M[0]); piv = []; r = 0
    for c in range(n):
        t = next((i for i in range(r, len(M)) if M[i][c]), None)
        if t is None: continue
        M[r], M[t] = M[t], M[r]; x = M[r][c]; M[r] = [y / x for y in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c]: f = M[i][c]; M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        piv.append(c); r += 1
    out = []
    for c in range(n):
        if c not in piv:
            x = [Q(0)] * n; x[c] = Q(1)
            for i, pc in enumerate(piv): x[pc] = -M[i][c]
            out.append(x)
    return out
def diagonal(G):
    G = [list(map(Q, r)) for r in G]; D = []
    while G:
        n = len(G); i = next((i for i in range(n) if G[i][i]), None)
        if i is None:
            i, j = next((i, j) for i in range(n) for j in range(n) if G[i][j])
            for c in range(n): G[i][c] += G[j][c]
            for c in range(n): G[c][i] += G[c][j]
        d = G[i][i]; D.append(d); R = [t for t in range(n) if t != i]
        G = [[G[a][b] - G[a][i] * G[i][b] / d for b in R] for a in R]
    return D

# ------------------------------------------------------------ blocks.  P = (n, k, m, r, s, f, g): rank n, j.j = n,
# A j = k j, (A - r)(A - s)x = m (x.j) j, multiplicities f, g of r, s on the complement of j;  (k - r)(k - s) = m n
class Block:
    def __init__(self, G, A, j=None):
        self.G = [list(map(Q, r)) for r in G]; self.A = [list(map(Q, r)) for r in A]; self.j = None if j is None else list(map(Q, j))
    def check(self, p, P, jj=None):
        """all axioms over Z_p; returns the determinant"""
        n0, k, m, r, s, f, g = P; G, A = self.G, self.A; n = len(G); R = range(n)
        J = self.j or [Q(0)] * n; w = [sum(G[a][b] * J[b] for b in R) for a in R]
        assert all(x.denominator % p for M in (G, A) for row in M for x in row)
        d = det(G); assert d and vp(d, p) == 0
        GA = mul(G, A); assert all(GA[a][b] == GA[b][a] for a in R for b in R)
        X = [[A[a][b] - (r if a == b else 0) for b in R] for a in R]; Y = [[A[a][b] - (s if a == b else 0) for b in R] for a in R]
        Z = mul(X, Y); assert all(Z[a][b] == m * J[a] * w[b] for a in R for b in R)
        if self.j:
            assert [sum(A[a][b] * J[b] for b in R) for a in R] == [k * x for x in J] and sum(a * b for a, b in zip(J, w)) == (jj or n0)
            assert all(x.denominator % p for x in J) and any(x and vp(x, p) == 0 for x in w)
        if p == 2:
            even = lambda x: x == 0 or vp(x, 2) >= 1
            assert all(even(G[a][a] - w[a]) and even(GA[a][a]) for a in R)
        return d
    def part(self, th):
        n = len(self.G); R = range(n); J = self.j or [Q(0)] * n
        M = [[self.A[a][b] - (th if a == b else 0) for b in R] for a in R]
        if self.j: M.append([sum(self.G[a][b] * J[b] for b in R) for a in R])
        K = kernel(M)
        return diagonal([[sum(x[a] * self.G[a][b] * y[b] for a in R for b in R) for y in K] for x in K]) if K else []
def cols(L): return [list(r) for r in zip(*L)]

def core(P, p, jj=None):
    """the block containing j (Lemma 2 of the note on the exact reach, with n, m in place of v, mu); jj = j.j"""
    n0, k, m, r, s, f, g = P; v = jj or n0; d = r - s
    if v % p: return 'J', Block([[v]], [[k]], [1])
    w = val(v, p); a = 1 if p == 2 else 0; al = {th: val(k - th, p) for th in (r, s)}
    for th in (r, s):
        t = Q(k - th, v)
        if al[th] >= w and (p > 2 or (th + t).numerator % 2 == 0 or th + t == 0):
            return 'P2', Block([[v, 1], [1, a]], cols([[k, 0], [t, th]]), [1, 0])
    n = val(m, p)
    if p > 2 and n == 0: return 'P3', Block([[v, 1, k], [1, 0, 0], [k, 0, m]], cols([[k, 0, 0], [0, 0, 1], [m, -r * s, r + s]]), [1, 0, 0])
    if n < min(al[r], al[s], w):
        th = s if g >= f else r; c2 = Q(k, 1 - v * a); c1 = -a * c2; z2 = Q(-r * s * a + m) - c1 * k; x = z2 / (1 - v * a); E = p ** n
        assert vp(z2, p) == n
        return 'P4', Block([[v, 1, 0, 0], [1, a, 0, 0], [0, 0, 0, -z2 / E], [0, 0, -z2 / E, -z2]],
                           cols([[k, 0, 0, 0], [c1, c2, E, -1], [x / E, -v * x / E, r + s - c2, (th - r - s + c2) / E], [0, 0, 0, th]]), [1, 0, 0, 0])
    e = val(d, 2); th, ot = (r, s) if al[r] == e else (s, r); E = 2 ** e; tau = Q(k - ot, v)
    assert p == 2 and al[th] == e and w > e and tau.denominator % 2 and (ot + tau).numerator % 2
    c2 = Q(1, 1 - E); c1 = -E * c2; uu = (v - c1) / E; j = [c1, c2, Q(E), Q(-1)]
    Ay = [tau * x for x in j]; Ay[0] += ot; Ay[1] += Q(th - ot, E)
    Aw = [(k * x - c1 * y) / E for x, y in zip(j, Ay)]; Aw[1] -= c2 * th / E; Aw[3] += Q(th, E)
    return 'P5', Block([[1, 1, 0, 0], [1, E, 0, 0], [0, 0, uu, (E - 1) * uu], [0, 0, (E - 1) * uu, E * (E - 1) * uu]],
                       cols([Ay, [0, th, 0, 0], Aw, [0, 0, 0, th]]), j)

H, E6 = ((0, 1), (1, 0)), ((2, 1), (1, 2))
def one_space(q, th): return Block(q, [[th if a == b else 0 for b in range(len(q))] for a in range(len(q))])
def glued(q, i, p, P, th):
    r, s = P[3], P[4]; ot = r + s - th; n = len(q); E = p ** i
    G = [[Q(0)] * (2 * n) for _ in range(2 * n)]; A = [[Q(0)] * (2 * n) for _ in range(2 * n)]
    for a in range(n):
        for b in range(n): G[a][n + b] = G[n + a][b] = Q(q[a][b]); G[n + a][n + b] = Q(E * q[a][b])
        A[a][a] = Q(ot); A[n + a][a] = Q(th - ot, E); A[n + a][n + a] = Q(th)
    return Block(G, A)
def choices(p, e, n):
    if p > 2:
        N = nonres(p)
        for a in range(0, min(2, n) + 1 if e else 1):
            for x in (1, N) if n > a else (1,):
                for y in (1, N) if a else (1,):
                    yield [(((1,),), 0, max(n - a - 1, 0)), (((x,),), 0, min(n - a, 1)), (((1,),), 1, max(a - 1, 0)), (((y,),), 1, min(a, 1))]
    else:
        odd = [()] + ([(x,) for x in (1, 3, 5, 7)] + [(x, y) for x in (1, 3, 5, 7) for y in (1, 3, 5, 7) if x <= y] if e > 1 else [])
        for od in odd:
            n1 = n - len(od)
            if n1 < 0 or n1 % 2: continue
            for T in (None, H, E6) if e else (None,):
                n2 = n1 // 2 - (T is not None)
                if n2 < 0: continue
                for x in (H, E6) if n2 else (H,):
                    yield [(((c,),), 1, 1) for c in od] + ([(T, 1, 1)] if T else []) + [(H, 0, max(n2 - 1, 0)), (x, 0, min(n2, 1))]

def local_types(P, p, th, want, seen, total=1, jj=None):
    """Hasse invariants of V_theta for local lattices with det V_theta in the class `want` and determinant `total`"""
    n0, k, m, r, s, f, g = P; ot = r + s - th; mt, mo = (f, g) if th == r else (g, f); v = jj or n0
    def ok(b, key):
        if key not in seen: seen[key] = rep(b.check(p, P, jj), p)
        return seen[key]
    name, B = core(P, p, jj); dB = ok(B, (p, 'core')); Pt, Po = form(B.part(th), p), form(B.part(ot), p); out = {}
    assert Pt[0] + Po[0] + 1 == len(B.G); whole = plus((1, rep(v, p), 1), (0, 1, 1), p)
    for U in choices(p, val(r - s, p), mt - Pt[0]):
        T, O, dt = Pt, Po, dB
        for q, i, c in U:
            if not c: continue
            b = glued(q, i, p, P, th) if i else one_space(q, th); x = ok(b, (p, q, i, th))
            if c % 2: dt = rep(dt * x, p)
            D = diagonal(q); T = plus(T, times(form([Q(p) ** i * y for y in D], p), c, p), p)
            if i: O = plus(O, times(form([-Q(p) ** i * y for y in D], p), c, p), p)
        if T[1] != rep(want, p) or T[2] in out: continue
        rest = mo - O[0]; unitb = ((1,),) if p > 2 else H; sz = len(unitb)
        if rest < sz or rest % sz: continue
        for last in (unitb, ((nonres(p),),) if p > 2 else E6):
            c = rest // sz - 1
            x = ok(one_space(unitb, ot), (p, unitb, 0, ot)) if c % 2 else 1
            if rep(dt * x * ok(one_space(last, ot), (p, last, 0, ot)), p) != rep(total, p): continue
            W = plus(plus(O, times(form(diagonal(unitb), p), c, p), p), form(diagonal(last), p), p)
            assert W[0] == mo and T[0] == mt; A = plus(plus(whole, W, p), T, p); out[T[2]] = (W[2], A)
        if len(out) == 2: break
    return name, out

# ------------------------------------------------------------ Theorem 1
def sign_ok(par):
    v, k, l, m = par; r, s, f, g = eigen(*par); d = r - s
    if d % 4 == 0 or any(q % 4 == 3 for q in primes(d)): return True
    th = (s if (k - s) % 2 else r) if d % 2 else (s if v % 2 or (k - s) % 4 == 2 else r); ot = r + s - th; mult = f if th == r else g
    vt = prod(q ** val(v, q) for q in primes(v) if q > 2 and (k - th) % q == 0)
    o = v // 2 if d % 2 == 0 and v % 2 == 0 and ot % 4 in (1, 2) else 0
    return (vt - mult - 1 + o) % 4 == 0
def criterion(par, p):
    """the condition of Theorem 1 (b): None if some prime divisor of d has even order modulo p"""
    v, k, l, m = par; r, s, f, g = eigen(*par); d = r - s; th = s if (k - r) % p == 0 else r
    if any(order(q, p) % 2 == 0 for q in primes(d)): return None
    return legendre(prod(q ** val(v, q) for q in primes(v) if d % q and (k - th) % q == 0), p) == 1

def free_symmetry(par, p):
    """Section 3: the lattice E of rank n = v/p with the orbit matrix, then reciprocity for the Hermitian part"""
    v, k, l, m = par; r, s, f, g = eigen(*par); d = r - s; n = v // p
    th = s if (k - r) % p == 0 else r; u = (g if th == s else f) // p; w = n - 1 - u
    P = (n, k, p * m, r, s, u, w) if th == r else (n, k, p * m, r, s, w, u)
    if min(u, w) < 6 or n < 17: return None, []
    free_herm = any(order(q, p) % 2 == 0 for q in primes(d)); odd = [q for q in primes(d) if q > 2]
    D0 = prod(q ** val(v, q) for q in primes(v) if d % q and q > 2 and (k - th) % q == 0)
    PP = sorted(set(primes(2 * d * n)) | {p}); seen = {}
    for x in (0, 1):
        for c in range(len(odd) + 1):
            for S in combinations(odd, c):
                D = D0 * 2 ** x * prod(S)
                if not free_herm and legendre(D, p) != 1: continue       # reciprocity: the symbol at p must be 1
                hs = []; names = []
                for q in PP:
                    nm, o = local_types(P, q, th, D, seen); names.append((2 if q == 2 else 'odd', nm))
                    if not o: break
                    for W, A in o.values(): assert A == (n, 1, 1)        # E is locally a sum of n squares
                    hs.append(sorted(o))
                else:
                    if any(len(h) == 2 for h in hs) or prod(h[0] for h in hs) == 1: return True, names
    return False, []

# ------------------------------------------------------------ Theorem 2: the missing Moore graph
V, K57, R7, S8 = 3250, 57, 7, -8
def rows():
    yield 3, 10, 0
    for c in range(7): yield 5, 0, 50 + 75 * c
    for c in range(6): yield 7, 2 + 7 * c, 49 * (c + 1)
    yield 11, 5, 55
    yield 13, 0, 65
    yield 19, 1, 57
def moore_row(p, a0, a1):
    """multiplicities, then a determinant D of the fixed part of the (-8)-eigenspace that fits at all primes"""
    chi8 = Q(57 + 7 * (a0 - 1) - a1, 15); chi7 = a0 - 1 - chi8; assert chi8.denominator == 1      # traces of sigma
    u7, u8 = Q(1729 - chi7, p), Q(1520 - chi8, p); assert u7.denominator == u8.denominator == 1
    u7, u8 = int(u7), int(u8); t7, t8 = 1729 - (p - 1) * u7, 1520 - (p - 1) * u8; n = (V - a0) // p
    assert min(t7, u7, t8, u8) > 20 and t7 + t8 + 1 == a0 + n and u7 + u8 == n and t8 % 2 == 0
    if p == 13: return (t7, u7, t8, u8), [('free action, Theorem 1', 0)] if free_symmetry((V, K57, 0, 1), 13)[0] else []
    P = (None, K57, 1, R7, S8, t7, t8); seen = {}; found = []
    nonsplit = [q for q in (3, 5) if q != p and order(q, p) % 2 == 0]
    for a in (0, 1):
        for b in (0, 1):
            for c in (0, 1):                                            # D = 13 * 3^a * 5^b * p^c, class modulo squares
                D = 13 * prod(q ** x for q, x in {3: a if p != 3 else 0, 5: b if p != 5 else 0, p: c}.items())
                if (p in (3, 5)) and ((p == 3 and a) or (p == 5 and b)): continue
                if (D // (2 ** val(D, 2)) - (-1) ** (t8 // 2)) % 4: continue                      # the prime 2
                # the prime p
                if p == 3: fine = c == t8 % 2 and legendre(D // 3 ** c, 3) == legendre(5, 3); need = 1
                elif p == 5: fine = c == t8 % 2; need = 0                                          # see five()
                else:
                    alpha = {7: legendre(2, 7), 11: legendre(-25, 11), 19: 1}[p]; fine = c == u8 % 2
                    need = legendre(D // p ** c, p) * alpha                                         # symbol of the Hermitian part at p
                if not fine: continue
                if need == -1 and not nonsplit: continue
                free = [q for q in (3, 5) if q != p]; hs = []
                for q in sorted({2, 3, 5, 13} - {p}):
                    nm, o = local_types(P, q, S8, D, seen, total=rep(Q(p) ** n, q), jj=V)
                    if not o: hs = None; break
                    hs.append(sorted(o))
                if hs and any(len(h) == 2 for h in hs): found.append((D, need))
    return (t7, u7, t8, u8), found

def five():
    """the local model at p = 5: the block of rank 3 over Z_5[G] that contains j (Section 5)"""
    G = [[650, 3, 0], [3, 0, 0], [0, 0, 1]]; w = [1, 0, 0]; x = [1, 5, 0]
    f = lambda a, b: sum(Q(a[i]) * G[i][j] * b[j] for i in range(3) for j in range(3)); I = range(3)
    gw = [f([int(i == t) for i in I], w) for t in I]; gx = [f([int(i == t) for i in I], x) for t in I]
    assert f(w, w) == 650 and f(x, x) == 680 and vp(det(G), 5) == 0 and (680 // 5) % 5 == 1
    B0 = [[(7 if a == b else 0) - Q(15, 680) * x[a] * gx[b] for b in I] for a in I]; B = [[(7 if a == b else 0) + Q(1, 13) * w[a] * gw[b] for b in I] for a in I]
    sub = lambda M, c: [[M[a][b] - (c if a == b else 0) for b in I] for a in I]
    assert mul(sub(B0, 7), sub(B0, -8)) == [[0] * 3] * 3                                          # the non-trivial part
    assert mul(sub(B, 7), sub(B, -8)) == [[5 * w[a] * gw[b] for b in I] for a in I]                # the fixed part, form divided by 5
    assert all((B[a][b] - B0[a][b]).numerator % 5 == 0 and B0[a][b].denominator % 5 for a in I for b in I)
    for c in range(7):
        n1, n2, n3, n4 = 343 - c, 303 - 4 * c, 1, 5 * c
        assert (2 + n1 + n4, 2 + n1 + n3, n2 + n3, 1 + n2 + n4) == moore_row(5, 0, 50 + 75 * c)[0] and 3 + n1 + n2 + n3 + n4 == 650
    # reciprocity: det of the fixed (-8)-part is a unit u2 u3 with (13 | 5) = -1, the Hermitian symbol at 5 is (u2 u4 | 5),
    # and 3 (order 4 modulo 5) does not split: u2 a non-square, u3 = u4 = 1 and one glued block at 3
    assert legendre(13, 5) == -1 and order(3, 5) == 4
def three():
    """the local model at p = 3: Petersen graph, A = 5 A_P + 2 on the complement of j, and four kinds of free blocks"""
    Vt = list(combinations(range(5), 2)); AP = [[int(not set(a) & set(b)) for b in Vt] for a in Vt]; I = range(10)
    M = [[5 * AP[a][b] + (2 if a == b else 0) for b in I] for a in I]; X = mul([[M[a][b] - 7 * (a == b) for b in I] for a in I], [[M[a][b] + 8 * (a == b) for b in I] for a in I])
    assert all(X[a][b] == X[0][0] for a in I for b in I)                                          # zero on sum-zero vectors
    K = kernel([[AP[a][b] + 2 * (a == b) for b in I] for a in I]); D = det([[sum(x * y for x, y in zip(a, b)) for b in K] for a in K])
    assert len(K) == 4 and rep(D, 3) == rep(5, 3) and rep(D, 5) == rep(5, 5)
    assert (5 + 572, 572 + 4, 4 + 4 + 504, 504) == moore_row(3, 10, 0)[0] and 572 + 4 + 504 == 1080
def fixed_graphs():
    """quadratic characters alpha of the (-8)-part of the fixed graph modulo p: star, pentagon"""
    for c in range(6):
        n = 2 + 7 * c; x = [1] + [-1] * (n - 1); A = lambda y: [sum(y[1:])] + [y[0]] * (n - 1)
        assert [(a + b) % 7 for a, b in zip(A(x), x)] == [0] * n and -8 % 7 == -1 % 7 and sum(a * a for a in x) % 7 == 2 and legendre(2, 7) == 1
    b = [[1, x, y, z, t] for x in range(11) for y in range(11) for z in range(11) for t in range(11)
         if (x + t - 3) % 11 == 0 and all((u - 3 * w) % 11 == 0 for u, w in ((1 + y, x), (x + z, y), (y + t, z), (z + 1, t)))]
    b = [y for y in b][:2]; assert -8 % 11 == 3 and len(b) == 2
    g = [[sum(p * q for p, q in zip(x, y)) for y in b] for x in b]; assert legendre(g[0][0] * g[1][1] - g[0][1] * g[1][0], 11) == -1 == legendre(13, 11)

def main():
    t0 = time.time(); here = os.path.dirname(os.path.abspath(__file__))
    sets = [tuple(map(int, x.split()[:4])) for x in open(os.path.join(here, '..', 'data', 'open_sets.txt')) if x[0].isdigit()]
    C = Counter(); names = Counter(); stop = None
    if '--part' in sys.argv: i = sys.argv.index('--part'); sets = sets[int(sys.argv[i + 1])::int(sys.argv[i + 2])]
    for par in sets:
        v, k, l, m = par; r, s, f, g = eigen(*par); d = r - s
        for p in primes(v):
            if p == 2 or d % p == 0: continue
            c = criterion(par, p); ok, nm = free_symmetry(par, p)
            if ok is None: C['too small'] += 1; continue
            assert sign_ok(par) and ok == (c is not False), (par, p, ok, c); C[c] += 1; names.update(nm)
    print(f'ok   Theorem 1 for {sum(C.values()) - C["too small"]} pairs (open set, p): {C[False]} excluded by the criterion and without a lattice,')
    print(f'     {C[True]} pass the criterion, {C[None]} have no condition at p; lattices constructed in all these cases; {C["too small"]} pairs below the bounds')
    five(); three(); fixed_graphs(); n = 0
    for p, a0, a1 in rows():
        t, found = moore_row(p, a0, a1); assert found, (p, a0, a1); n += 1
        print(f'ok   Moore graph, p = {p:2}, {a0:2} fixed vertices, {a1:3} moved to neighbours: multiplicities {t}, det = {found[0][0]}')
    print(f'PRIME SYMMETRIES PASSED ({time.time() - t0:.0f} s), {n} rows')
if __name__ == '__main__': main()
