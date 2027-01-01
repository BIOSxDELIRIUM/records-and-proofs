"""Checks for the note "Where the lattice method for strongly regular graphs ends".
Exact arithmetic, standard library only.

  python3 exact_reach.py            the sign condition on Brouwer's table, and lattices for all open sets
For every open parameter set the program follows the proof of Theorem 1: it chooses the determinant and the
Hasse invariants of an eigenspace, writes down a local lattice at each prime dividing 2dv as an explicit Gram
matrix with the matrix of A, checks all axioms at that prime, and checks the product formula."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import isqrt, prod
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

def eigen(v, k, l, m):
    D = (l - m) ** 2 + 4 * (k - m); q = isqrt(D)
    if q * q != D or q == 0: return None
    r, s = ((l - m) + q) // 2, ((l - m) - q) // 2
    num = -k - s * (v - 1)
    if num % (r - s): return None
    f = num // (r - s); g = v - 1 - f
    return (r, s, f, g) if f > 0 and g > 0 else None

def minus_one_is_square(d):
    return d % 4 != 0 and all(p % 4 == 1 for p in primes(d) if p > 2)

def side(par):
    """the eigenvalue theta of Theorem 1 (for d odd or d = 2 mod 4)"""
    v, k, l, m = par; r, s, f, g = eigen(*par); d = r - s
    if d % 2: return s if (k - s) % 2 else r
    if v % 2: return s
    return s if (k - s) % 4 == 2 else r

def sign_condition(par):
    """True if condition (i) or (ii) of Theorem 1 holds"""
    v, k, l, m = par; r, s, f, g = eigen(*par); d = r - s
    if not minus_one_is_square(d): return True
    th = side(par); ot = r + s - th; mult = f if th == r else g
    vt = prod(q ** val(v, q) for q in primes(v) if q > 2 and (k - th) % q == 0)
    o = v // 2 if d % 2 == 0 and v % 2 == 0 and ot % 4 in (1, 2) else 0
    assert (mult - o) % 2 == 0
    return (vt - mult - 1 + o) % 4 == 0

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

# ------------------------------------------------------------ blocks: Gram matrix G, matrix A (columns), vector j
class Block:
    def __init__(self, G, A, j=None):
        self.G = [list(map(Q, r)) for r in G]; self.A = [list(map(Q, r)) for r in A]; self.j = None if j is None else list(map(Q, j))
    def check(self, p, par):
        """all axioms of an SRG lattice over Z_p; returns the determinant"""
        v, k, l, m = par; r, s, f, g = eigen(*par); G, A = self.G, self.A; n = len(G); R = range(n)
        J = self.j or [Q(0)] * n; w = [sum(G[a][b] * J[b] for b in R) for a in R]
        assert all(x.denominator % p for M in (G, A) for row in M for x in row)
        d = det(G); assert d and vp(d, p) == 0
        GA = mul(G, A); assert all(GA[a][b] == GA[b][a] for a in R for b in R)
        X = [[A[a][b] - (r if a == b else 0) for b in R] for a in R]; Y = [[A[a][b] - (s if a == b else 0) for b in R] for a in R]
        P = mul(X, Y); assert all(P[a][b] == m * J[a] * w[b] for a in R for b in R)
        if self.j:
            assert [sum(A[a][b] * J[b] for b in R) for a in R] == [k * x for x in J] and sum(a * b for a, b in zip(J, w)) == v
            assert all(x.denominator % p for x in J) and any(x and vp(x, p) == 0 for x in w)
        if p == 2:
            even = lambda x: x == 0 or vp(x, 2) >= 1
            assert all(even(G[a][a] - w[a]) and even(GA[a][a]) for a in R)
        return d
    def part(self, th):
        """the form on the theta-eigenspace orthogonal to j, diagonalized"""
        n = len(self.G); R = range(n); J = self.j or [Q(0)] * n
        M = [[self.A[a][b] - (th if a == b else 0) for b in R] for a in R]
        if self.j: M.append([sum(self.G[a][b] * J[b] for b in R) for a in R])
        K = kernel(M)
        return diagonal([[sum(x[a] * self.G[a][b] * y[b] for a in R for b in R) for y in K] for x in K]) if K else []
def cols(L): return [list(r) for r in zip(*L)]

def core(par, p):
    """the block containing j, Lemma 2"""
    v, k, l, m = par; r, s, f, g = eigen(*par); d = r - s
    if v % p: return 'J', Block([[v]], [[k]], [1])
    w = val(v, p); a = 1 if p == 2 else 0; al = {th: val(k - th, p) for th in (r, s)}
    for th in (r, s):
        if al[th] >= w and (p > 2 or (th + Q(k - th, v)).numerator % 2 == 0 or th + Q(k - th, v) == 0):
            return 'P2', Block([[v, 1], [1, a]], cols([[k, 0], [Q(k - th, v), th]]), [1, 0])
    n = val(m, p)
    if p > 2 and n == 0: return 'P3', Block([[v, 1, k], [1, 0, 0], [k, 0, m]], cols([[k, 0, 0], [0, 0, 1], [m, k - m, l - m]]), [1, 0, 0])
    if n < min(al[r], al[s], w):
        th = s if g >= f else r; c2 = Q(k, 1 - v * a); c1 = -a * c2; z2 = Q((k - m) * a + m) - c1 * k; x = z2 / (1 - v * a); P = p ** n
        assert vp(z2, p) == n
        return 'P4', Block([[v, 1, 0, 0], [1, a, 0, 0], [0, 0, 0, -z2 / P], [0, 0, -z2 / P, -z2]],
                           cols([[k, 0, 0, 0], [c1, c2, P, -1], [x / P, -v * x / P, r + s - c2, (th - r - s + c2) / P], [0, 0, 0, th]]), [1, 0, 0, 0])
    e = val(d, 2); th, ot = (r, s) if al[r] == e else (s, r); E = 2 ** e; tau = Q(k - ot, v)
    assert p == 2 and al[th] == e and w > e and tau.denominator % 2 and (ot + tau).numerator % 2
    u = 1; c2 = Q(1, u - E); c1 = -E * c2; uu = (v - c1) / E; j = [c1, c2, Q(E), Q(-1)]
    Ay = [tau * x for x in j]; Ay[0] += ot; Ay[1] += Q(th - ot, E)
    Aw = [(k * x - c1 * y) / E for x, y in zip(j, Ay)]; Aw[1] -= c2 * th / E; Aw[3] += Q(th, E)
    return 'P5', Block([[1, u, 0, 0], [u, E * u, 0, 0], [0, 0, uu, (E - 1) * uu], [0, 0, (E - 1) * uu, E * (E - 1) * uu]],
                       cols([Ay, [0, th, 0, 0], Aw, [0, 0, 0, th]]), j)

H, E6 = ((0, 1), (1, 0)), ((2, 1), (1, 2))
def one_space(q, th): return Block(q, [[th if a == b else 0 for b in range(len(q))] for a in range(len(q))])
def glued(q, i, p, par, th):
    """p^i q on the theta-side and -p^i q on the other side, glued"""
    r, s, f, g = eigen(*par); ot = r + s - th; n = len(q); P = p ** i
    G = [[Q(0)] * (2 * n) for _ in range(2 * n)]; A = [[Q(0)] * (2 * n) for _ in range(2 * n)]
    for a in range(n):
        for b in range(n): G[a][n + b] = G[n + a][b] = Q(q[a][b]); G[n + a][n + b] = Q(P * q[a][b])
        A[a][a] = Q(ot); A[n + a][a] = Q(th - ot, P); A[n + a][n + a] = Q(th)
    return Block(G, A)

def choices(p, e, n):
    """the part outside the core on the theta-side (rank n), smallest choices first: list of (matrix, i, number)"""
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

def local_types(par, p, th, want, seen):
    """Hasse invariants h such that the local lattice exists with det V_theta in the class `want`"""
    v, k, l, m = par; r, s, f, g = eigen(*par); d = r - s; ot = r + s - th; mt, mo = (f, g) if th == r else (g, f)
    def ok(b, key):
        if key not in seen: seen[key] = rep(b.check(p, par), p)
        return seen[key]
    name, B = core(par, p); dB = ok(B, (p, 'core')); Pt, Po = form(B.part(th), p), form(B.part(ot), p); out = {}
    assert Pt[0] + Po[0] + 1 == len(B.G)
    for U in choices(p, val(d, p), mt - Pt[0]):
        T, O, dt = Pt, Po, dB
        for q, i, c in U:
            if not c: continue
            b = glued(q, i, p, par, th) if i else one_space(q, th); x = ok(b, (p, q, i, th))
            if c % 2: dt = rep(dt * x, p)
            D = diagonal(q); T = plus(T, times(form([Q(p) ** i * y for y in D], p), c, p), p)
            if i: O = plus(O, times(form([-Q(p) ** i * y for y in D], p), c, p), p)
        if T[1] != rep(want, p) or T[2] in out: continue
        rest = mo - O[0]; unitb = ((1,),) if p > 2 else H; sz = len(unitb)
        if rest < sz or rest % sz: continue
        for last in (unitb, ((nonres(p),),) if p > 2 else E6):
            c = rest // sz - 1
            x = ok(one_space(unitb, ot), (p, unitb, 0, ot)) if c % 2 else 1
            if rep(dt * x * ok(one_space(last, ot), (p, last, 0, ot)), p) != 1: continue
            W = plus(plus(O, times(form(diagonal(unitb), p), c, p), p), form(diagonal(last), p), p)
            assert W[0] == mo and T[0] == mt
            assert plus(plus((1, rep(v, p), 1), W, p), T, p) == (v, 1, 1)      # the whole space is a sum of v squares
            out[T[2]] = (name, U, last, W[2])
        if len(out) == 2: break
    return name, out

def lattice(par):
    """True if the construction of Section 4 succeeds; also returns the names of the cores used"""
    v, k, l, m = par; r, s, f, g = eigen(*par); d = r - s; names = []
    th = side(par) if d % 4 else (r if f <= g else s)
    D0 = prod(q ** val(v, q) for q in primes(v) if q > 2 and d % q and (k - th) % q == 0)
    P = sorted(set(primes(2 * d * v))); seen = {}; odd = [q for q in primes(d) if q > 2]
    for x in (0, 1):
        for S in [()] + [(q,) for q in odd if q % 4 == 3][:1]:
            D = D0 * 2 ** x * prod(S); hs = []; names = []
            for p in P:
                nm, o = local_types(par, p, th, D, seen); names.append((2 if p == 2 else 'odd', nm)); hs.append(sorted(o))
                if not o: break
            if all(hs) and (any(len(h) == 2 for h in hs) or prod(h[0] for h in hs) == 1): return True, names
    return False, names

def main():
    t0 = time.time(); here = os.path.dirname(os.path.abspath(__file__)); from collections import Counter
    rows = [x.split() for x in open(os.path.join(here, '..', 'data', 'brouwer_integral.txt')) if x[0].isdigit()]
    rows = [(tuple(map(int, x[:4])), x[4]) for x in rows]; comp = lambda v, k, l, m: (v, v - k - 1, v - 2 - 2 * k + m, v - 2 * k + l)
    C = Counter((st, sign_condition(par)) for par, st in rows); assert all(sign_condition(par) == sign_condition(comp(*par)) for par, st in rows)
    assert C[('exists', False)] == 0 and C[('open', False)] == 0
    print(f"ok   {len(rows)} pairs with integral eigenvalues: the condition fails for {C[('none', False)]}, all marked nonexistent;")
    print(f"     it holds for all {C[('exists', True)]} existing and all {C[('open', True)]} open pairs; graph and complement always agree")
    small = [par for par, st in rows if st != 'exists' and min(eigen(*par)[2:]) < 6]
    todo = [par for par, st in rows if st == 'open'] + [(3250, 57, 0, 1)]
    assert not [x for x in small if x in todo]; names = Counter()
    if '--part' in sys.argv: i = sys.argv.index('--part'); a, b = int(sys.argv[i + 1]), int(sys.argv[i + 2]); todo = todo[a::b]
    for par in todo:
        ok, nm = lattice(par); assert ok, par; names.update(nm)
    print(f'ok   SRG lattices constructed locally, product formula satisfied: {len(todo)} sets (open sets and 3250 57 0 1)')
    print('     cores used:', ', '.join(f'{n} at {p}: {c}' for (p, n), c in sorted(names.items(), key=str)))
    bad = [par for par, st in rows if not sign_condition(par) and min(eigen(*par)[2:]) >= 6][:12]
    assert not any(lattice(par)[0] for par in bad); print(f'ok   the same search finds no lattice for {len(bad)} sets that fail the condition')
    print('EXACT REACH PASSED (%.0f s)' % (time.time() - t0))
if __name__ == '__main__': main()
