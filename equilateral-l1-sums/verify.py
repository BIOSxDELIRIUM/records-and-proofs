#!/usr/bin/env python3
"""Checks the computer part of the theorem: E^a (+)_1 E^b contains a+b+1 points with all distances 1, for all a, b >= 1.
Standard library only.  All inequalities are decided in interval arithmetic on integers (numbers x/2^S) with outward rounding.

  python3 verify.py            everything
  python3 verify.py 28 40      build the points for one pair (a,b) and print the largest error

See README.md for the statements.  Lemma 3: the blocks (4,4q;4q+4) for all q >= 3.  Lemma 4: the blocks (3,5;8) and (5,10;15)."""
import sys, os, json, time
from math import isqrt, sqrt
from fractions import Fraction as Fr

if not __debug__:
    raise SystemExit('run this without -O: its checks are assert statements')

HERE = os.path.dirname(os.path.abspath(__file__))
S = 160; ONE = 1 << S

# ---------------------------------------------------------------- intervals
class I:
    __slots__ = ('lo', 'hi')
    def __init__(s, lo, hi):
        if lo > hi: raise ValueError('empty interval')
        s.lo = lo; s.hi = hi
    def __add__(x, y): y = iv(y); return I(x.lo + y.lo, x.hi + y.hi)
    __radd__ = __add__
    def __neg__(x): return I(-x.hi, -x.lo)
    def __sub__(x, y): y = iv(y); return I(x.lo - y.hi, x.hi - y.lo)
    def __rsub__(x, y): return iv(y) - x
    def __mul__(x, y):
        y = iv(y); p = (x.lo * y.lo, x.lo * y.hi, x.hi * y.lo, x.hi * y.hi)
        return I(min(p) >> S, -((-max(p)) >> S))
    __rmul__ = __mul__
    def inv(x):
        if x.lo <= 0 <= x.hi: raise ZeroDivisionError('interval contains 0')
        n = 1 << (2 * S); return I(n // x.hi, -((-n) // x.lo))
    def __truediv__(x, y): return x * iv(y).inv()
    def __rtruediv__(x, y): return iv(y) * x.inv()
    def sqrt(x):
        if x.lo < 0: raise ValueError('sqrt of a negative number')
        a = isqrt(x.lo << S); b = isqrt(x.hi << S); return I(a, b + 1)
    def mid(x): m = (x.lo + x.hi) >> 1; return I(m, m)
    def mag(x): return max(abs(x.lo), abs(x.hi))
    def __float__(x): return (x.lo + x.hi) / 2 / ONE

def iv(x):
    if isinstance(x, I): return x
    if isinstance(x, int): return I(x * ONE, x * ONE)
    if isinstance(x, (str, Fr)):
        f = Fr(x); n = f.numerator * ONE; return I(n // f.denominator, -((-n) // f.denominator))
    raise TypeError('no floats in a proof: %r' % (x,))
def hull(a, b): a, b = iv(a), iv(b); return I(min(a.lo, b.lo), max(a.hi, b.hi))
def pos(x): return x.lo > 0
def sq(x): return x.sqrt() if not isinstance(x, float) else sqrt(x)

class D:
    """value and gradient (forward differentiation), over intervals or floats"""
    __slots__ = ('v', 'g')
    def __init__(s, v, g): s.v = v; s.g = g
    def __add__(x, y): return D(x.v + y.v, [a + b for a, b in zip(x.g, y.g)]) if isinstance(y, D) else D(x.v + y, x.g)
    __radd__ = __add__
    def __neg__(x): return D(-x.v, [-a for a in x.g])
    def __sub__(x, y): return x + (-y)
    def __rsub__(x, y): return (-x) + y
    def __mul__(x, y): return D(x.v * y.v, [a * y.v + x.v * b for a, b in zip(x.g, y.g)]) if isinstance(y, D) else D(x.v * y, [a * y for a in x.g])
    __rmul__ = __mul__
    def inv(x): w = 1 / x.v; m = -(w * w); return D(w, [a * m for a in x.g])
    def sqrt(x): r = sq(x.v); w = 1 / (2 * r); return D(r, [a * w for a in x.g])

# ---------------------------------------------------------------- existence of a zero (Krawczyk)
def finv(M):
    """approximate inverse in floating point; its quality matters, its correctness does not"""
    n = len(M); A = [list(map(float, r)) + [1. * (i == j) for j in range(n)] for i, r in enumerate(M)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(A[r][c])); A[c], A[p] = A[p], A[c]; d = A[c][c]; A[c] = [x / d for x in A[c]]
        for r in range(n):
            if r != c and A[r][c]: f = A[r][c]; A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return [r[n:] for r in A]
def krawczyk(F0, J, rad):
    """F0 encloses F(m), J encloses the derivative of F on the box m +- rad.  True if -Y F0 + (1 - Y J)[-rad,rad] lies inside (-rad,rad);
    then F has a zero in the box (Krawczyk 1969; Brouwer's theorem)."""
    n = len(F0)
    try: Y = [[iv(Fr(x)) for x in r] for r in finv([[float(x) for x in r] for r in J])]
    except (ZeroDivisionError, OverflowError, ValueError): return False
    for i in range(n):
        c = iv(0)
        for j in range(n): c = c - Y[i][j] * F0[j]
        for j in range(n):
            e = iv(int(i == j))
            for l in range(n): e = e - Y[i][l] * J[l][j]
            m = I(-rad[j].hi, rad[j].hi); c = c + e * m
        if not (c.hi < rad[i].lo and c.lo > -rad[i].lo): return False
    return True

# ---------------------------------------------------------------- Lemma 3: blocks (4, 4q; 4q+4), t = 1/q
def famC(t, w, ze):
    """F0, F1 (both must vanish) and the quantities that must be positive; w = place of the satellites, z = 1/2 + t ze"""
    th = Fr(1, 3) if not isinstance(t.v if isinstance(t, D) else t, float) else 1 / 3
    half = Fr(1, 2) if isinstance(th, Fr) else .5; c34 = Fr(3, 4) if isinstance(th, Fr) else .75
    if isinstance(th, Fr): th, half, c34 = iv(th), iv(half), iv(c34)
    z = t * ze + half; n2 = (w * w - w * (2 * th) + 1).inv(); n = n2.sqrt(); tz = t * z * z * half
    def b(ip):                                              # entry of the matrix divided by t, for inner product ip
        u = (1 - ip) * c34; return z * u.sqrt() - tz * u - half
    b0 = t * 0 - half
    g0 = b(n * (1 - w * th)); g1 = b(n * (w - th)); g2 = b(n * (w + 1) * (-th))        # vertex i, j, other  against satellite (i,j)
    ww = w * w
    b1 = b(n2 * (1 - w * (2 * th) - ww * th)); b2 = b(n2 * (ww - w * (2 * th) - th))   # (i,j'), (i',j)
    b3 = b(n2 * (w * 2 - th - ww * th)); b4 = b(n2 * (w * (1 - th) - th - ww * th))    # (j,i);  (i',i) and (j,j')
    b6 = b(n2 * (w * 2 + 1 + ww) * (-th))                                              # disjoint
    mu = t * (-2) + 1; lam = tz - z; Acc = z * 3 - tz * 3 - 2
    X0 = (ze - z * z * half) * 3 - Acc * 2; X1 = z * z * half - ze - lam * 2
    triv = t * (b0 + b3 + (b1 + b2 + b4 + b4 + b6) * 2) + half; h = g0 + g1 + g2 * 2
    F0 = X0 * triv - mu * h * h * 3
    p = t * (b0 + b1 * 2 - b2 - b4 - b6) + half; q = t * (b3 + b4 - b1 - b6); r = t * (b3 + b4 - b2 - b6); s = t * (b0 + b2 * 2 - b1 - b4 - b6) + half
    r1 = g0 * 3 - g1 - g2 * 2; r2 = g1 * 3 - g0 - g2 * 2; c1 = g0 - g2; c2 = g1 - g2; det = p * s - q * r
    F1 = X1 * det - mu * (r1 * (s * c1 - q * c2) + r2 * (p * c2 - r * c1))
    e2 = t * (b0 + b3 + b6 * 2 - b1 - b2 - b4 * 2) + half; e3 = t * (b0 - b3 - b1 - b2 + b4 * 2) + half
    return F0, F1, (triv, det, p + s, e2, e3, mu, 1 - z * z * 3, z)

def detcheck(t, w, ze):
    """relative error in  det K = t^4 F0 F1^3 e2^2 e3^3,  K the 16 x 16 matrix of the block written down directly from the definition (floating point)"""
    F0, F1, (_a, _b, _c, e2, e3, _d, _e, z) = famC(*(D(x, []) for x in (t, w, ze))); F0, F1, e2, e3, z = F0.v, F1.v, e2.v, e3.v, z.v; V = simplex_vecs(4); n = 1 / sqrt(1 - 2 * w / 3 + w * w); R = sqrt(3 / 8) * t * z
    X = [([R * x for x in v], 1 / t - 2) for v in V] + [([R * n * (x + w * y) for x, y in zip(V[i], V[j])], 1.) for i in range(4) for j in range(4) if i != j]
    def dist(x, y): return sqrt(sum((a - b) ** 2 for a, b in zip(x, y)))
    K = [[m * ((1 - t) / 2 - (1 - (dist(x, y) if i != j else 0.)) ** 2 / 2) + .5 * (i == j) for j, (y, m) in enumerate(X)] for i, (x, _) in enumerate(X)]; d = 1.
    for c in range(16):
        p = max(range(c, 16), key=lambda r: abs(K[r][c])); d *= K[p][c] * (1 if p == c else -1); K[c], K[p] = K[p], K[c]
        for r in range(c + 1, 16): f = K[r][c] / K[c][c]; K[r] = [x - f * y for x, y in zip(K[r], K[c])]
    e = t ** 4 * F0 * F1 ** 3 * e2 ** 2 * e3 ** 3; return abs(d - e) / max(abs(e), 1e-9)

def checkC(cert):
    """cert: rows [t0, t1, w, ze, rad_w, rad_ze]"""
    end = Fr(0); zero, one = iv(0), iv(1)
    for t0, t1, w, ze, rw, rz in ([Fr(x) for x in r] for r in cert):
        if t0 != end or t1 <= t0 or rw <= 0 or rz <= 0: return False
        if not (w - rw > 0 and w + rw < 1): return False                               # 0 < w < 1: all points v_i, u_ij differ, so F0, F1 are smooth
        end = t1; T = hull(t0, t1); tm = (t0 + t1) / 2; m = [iv(w), iv(ze)]; rad = [iv(rw), iv(rz)]
        try:
            P = famC(D(iv(tm), [zero] * 3), *(D(x, [zero] * 3) for x in m))
            A = famC(D(T, [one, zero, zero]), *(D(x, [zero] * 3) for x in m))
            B = famC(D(T, [one, zero, zero]), D(hull(w - rw, w + rw), [zero, one, zero]), D(hull(ze - rz, ze + rz), [zero, zero, one]))
        except (ValueError, ZeroDivisionError): return False
        dT = T - iv(tm); F = [P[i].v + A[i].g[0] * dT for i in (0, 1)]                 # mean value theorem in t
        if not krawczyk(F, [B[i].g[1:] for i in (0, 1)], rad): return False
        if not all(pos(x.v) for x in B[2]): return False
    return end >= Fr(1, 3)

# ---------------------------------------------------------------- Lemma 4: single blocks of radius 1/2
def gram(p, R):
    """x_i = R (2p_i, |p_i|^2 - 1)/(1 + |p_i|^2);  entries 1/4 - (1 - |x_i - x_j|)^2/2, on the diagonal 1/4"""
    N = len(p); h = [sum((x * x for x in r), iv(1)) for r in p]; G = [[iv(Fr(1, 4))] * N for _ in range(N)]; r = [[iv(0)] * N for _ in range(N)]; d2 = [[None] * N for _ in range(N)]
    for i in range(N):
        for j in range(i):
            s = iv(0)
            for x, y in zip(p[i], p[j]): e = x - y; s = s + e * e
            v = 2 * R * (s / (h[i] * h[j])).sqrt(); e = 1 - v; d2[i][j] = d2[j][i] = s; r[i][j] = r[j][i] = v; G[i][j] = G[j][i] = iv(Fr(1, 4)) - e * e * iv(Fr(1, 2))
    return G, r, d2, h
def schur(G, k):
    """Schur complement C - B^T A^-1 B of the first N-k points and W = (-A^-1 B; 1); raises unless A is positive definite"""
    N = len(G); n = N - k; M = [list(r) for r in G[:n]]
    for c in range(n):
        if not pos(M[c][c]): raise ValueError('not positive definite')
        w = M[c][c].inv()
        for r in range(c + 1, n):
            f = M[r][c] * w
            for j in range(c + 1, N): M[r][j] = M[r][j] - f * M[c][j]
    W = [[None] * k for _ in range(n)] + [[iv(int(i == j)) for j in range(k)] for i in range(k)]
    for q in range(k):
        for r in range(n - 1, -1, -1):
            s = -M[r][n + q]
            for j in range(r + 1, n): s = s - M[r][j] * W[j][q]
            W[r][q] = s / M[r][r]
    Sc = [[G[n + a][n + b] + sum((G[n + a][j] * W[j][b] for j in range(n)), iv(0)) for b in range(k)] for a in range(k)]
    return Sc, W
def jac(p, R, free, k):
    G, r, d2, h = gram(p, R); Sc, W = schur(G, k); N = len(p); J = []
    for i, a in free:
        if i < 0:                                                                      # derivative with respect to R
            V = [[sum(((1 - r[x][j]) * r[x][j] * W[j][q] for j in range(N) if j != x), iv(0)) / R for q in range(k)] for x in range(N)]
            J.append([sum((W[l][x] * V[l][y] for l in range(N)), iv(0)) for x in range(k) for y in range(x, k)]); continue
        v = [iv(0)] * k
        for j in range(N):
            if j == i: continue
            dg = (1 - r[i][j]) * r[i][j] * ((p[i][a] - p[j][a]) / d2[i][j] - p[i][a] / h[i])
            for q in range(k): v[q] = v[q] + dg * W[j][q]
        J.append([W[i][x] * v[y] + W[i][y] * v[x] for x in range(k) for y in range(x, k)])
    return [Sc[x][y] for x in range(k) for y in range(x, k)], [list(c) for c in zip(*J)]
def checkD(c, k, be):
    """a block (k, be; k+be) of radius 1/2 exists near the points of the certificate"""
    p = [[Fr(x) for x in r] for r in c['p']]; R = Fr(c['R']); free = [tuple(f) for f in c['free']]; rad = Fr(c['rad'])
    if len(p) != k + be or any(len(r) != k - 2 for r in p) or len(set(free)) != len(free) or len(free) != k * (k + 1) // 2 or R <= 0 or rad <= 0: return False
    if not (2 * (R + rad) + 1) ** 2 < 2 or free[0] != (-1, 0) or any(i < 0 for i, _ in free[1:]): return False   # R < (1 - 1/sqrt 2)/sqrt 2
    try:
        m = [[iv(x) for x in r] for r in p]; F = jac(m, iv(R), free, k)[0]; RB = hull(R - rad, R + rad)
        for i, a in free[1:]: m[i][a] = hull(p[i][a] - rad, p[i][a] + rad)
        J = jac(m, RB, free, k)[1]                                                     # also shows A > 0 on the whole box
        r = gram(m, RB)[1]                                                             # R > 0 and |x_i - x_j| > 0 on the whole box: the equations are smooth
        if not (pos(RB) and all(pos(r[i][j]) for i in range(k + be) for j in range(i))): return False
    except (ValueError, ZeroDivisionError): return False
    return krawczyk(F, J, [iv(rad)] * len(free))

# ---------------------------------------------------------------- the points themselves, in floating point (illustration, not proof)
def load(n):
    with open(os.path.join(HERE, 'data', n)) as f: return json.load(f)
def simplex_vecs(k): 
    """k unit vectors in R^(k-1) with inner products -1/(k-1)"""
    V = []
    for i in range(k):
        v = []
        for j in range(k - 1): v.append(0. if j > i else (sqrt((k - j) * (k - j - 1)) / (k - j) if j == i else -1 / sqrt((k - j) * (k - j - 1))))
        V.append([x * sqrt(k / (k - 1)) for x in v])
    return V
def block_xy(X, Q2, be):
    """X -> list of (x, y): y from a Cholesky factorisation with pivoting, stopped after be steps"""
    N = len(X); G = [[Q2 - .5 * (1 - sqrt(sum((a - b) ** 2 for a, b in zip(x, y)))) ** 2 if i != j else Q2 for j, y in enumerate(X)] for i, x in enumerate(X)]; Y = [[] for _ in X]; d = [Q2] * N
    for _ in range(be):
        p = max(range(N), key=lambda i: d[i]); s = sqrt(d[p]); yp = list(Y[p]); done = [(G[i][p] - sum(a * b for a, b in zip(Y[i], yp))) / s for i in range(N)]
        for i in range(N): Y[i].append(done[i]); d[i] = Q2 - sum(a * a for a in Y[i])
    return list(zip(X, Y))
def simplex_block(q): return (1, q - 1, 0., [([], y) for y in ([[x * sqrt((q - 1) / (2 * q)) for x in v] for v in simplex_vecs(q)] if q > 1 else [[]])])
def famC_block(q):
    t = 1 / q; row = next(r for r in load('family4.json') if Fr(r[0]) <= Fr(1, q) <= Fr(r[1])); w, ze = float(Fr(row[2])), float(Fr(row[3]))
    for _ in range(30):
        A, B, _x = famC(D(t, [0., 0.]), D(w, [1., 0.]), D(ze, [0., 1.])); dt = A.g[0] * B.g[1] - A.g[1] * B.g[0]
        w -= (A.v * B.g[1] - B.v * A.g[1]) / dt; ze -= (B.v * A.g[0] - A.v * B.g[0]) / dt
    R = t * (.5 + t * ze) * sqrt(3 / 8); V = simplex_vecs(4); n = 1 / sqrt(1 - 2 * w / 3 + w * w)
    X = [[R * x for x in V[i]] for i in range(4) for _ in range(q - 2)] + [[R * n * (x + w * y) for x, y in zip(V[i], V[j])] for i in range(4) for j in range(4) if i != j]
    return (4, 4 * q, R, block_xy(X, (q - 1) / (2 * q), 4 * q))
def cert_block(name):
    c = load(name); R = float(Fr(c['R'])); X = []
    for r in c['p']: r = [float(Fr(x)) for x in r]; h = 1 + sum(x * x for x in r); X.append([2 * R * x / h for x in r] + [R * (h - 2) / h])
    return (c['k'], c['be'], R, block_xy(X, .25, c['be']))
def recipe(a, b):
    """the blocks used for a <= b: (radius index q, list of main blocks, number of small extra simplices)"""
    if a == b: return 2, ['s2'] * a, 1, 1
    q = b // (a + 1) + 1; r = b % (a + 1); L = []
    if q == 2:
        L = ['5'] * (r // 5); r %= 5
        if r > 2: L.append('3'); r -= 2
        used = 5 * L.count('5') + 3 * L.count('3')
    else: L = ['4'] * (r // 4); r %= 4; used = 4 * len(L)
    return q, L + ['s%d' % q] * (a + 1 - used - r), r, q + 1
def points(a, b):
    if a > b: return [(y, x) for x, y in points(b, a)]
    q, main, extra, e = recipe(a, b); cache = {}
    def get(n):
        if n not in cache: cache[n] = cert_block('block_5_10.json') if n == '5' else cert_block('block_3_5.json') if n == '3' else famC_block(q) if n == '4' else simplex_block(int(n[1:]))
        return cache[n]
    groups = [([get(n) for n in main], (q - 1) / (2 * q))] + ([([get('s%d' % e)] * extra, (e - 1) / (2 * e))] if extra else [])
    assert sum(B[0] for g, _ in groups for B in g) == a + 1 and sum(B[1] for g, _ in groups for B in g) == b
    dims = sum(B[0] - 1 for g, _ in groups for B in g); off = dims; pts = []; ox = oy = 0; foot = []; tot = dims + sum(len(g) for g, _ in groups)
    for g, Q2 in groups:
        s2 = (1 - sqrt(2 * Q2)) ** 2 / 2; w = [s2 - B[2] ** 2 for B in g]; assert min(w) > 0; eta = 1 / sum(1 / x for x in w); foot.append((s2, eta, off, w))
        for i, B in enumerate(g):
            for x, y in B[3]:
                X = [0.] * tot; Y = [0.] * b; X[ox:ox + len(x)] = x; Y[oy:oy + len(y)] = y
                X[off + i] = sqrt(w[i]); pts.append((X, Y, len(foot) - 1))
            ox += B[0] - 1; oy += B[1]
        off += len(g)
    # every group spans an affine space of dimension (number of blocks - 1); Householder reflection makes its normal a coordinate axis
    for gi, (s2, eta, o, w) in enumerate(foot):
        m = len(w); nv = [sqrt(eta / x) for x in w]; u = list(nv); u[-1] += 1; nn = sum(x * x for x in u)
        for X, Y, g in pts:
            if g != gi: continue
            z = X[o:o + m]; c = 2 * sum(x * y for x, y in zip(z, u)) / nn; X[o:o + m] = [x - c * y for x, y in zip(z, u)]
    if extra:
        (sA, eA, oA, wA), (sB, eB, oB, wB) = foot; g2 = (1 - sqrt((q - 1) / (2 * q) + (e - 1) / (2 * e))) ** 2; h2 = g2 - sA - sB + eA + eB; assert h2 >= 0
        out = []
        for X, Y, g in pts: X[oB + len(wB) - 1] = sqrt(h2) * g; del X[oA + len(wA) - 1]; out.append((X, Y))
    else:
        out = []
        for X, Y, g in pts: del X[-1]; out.append((X, Y))
    assert len(out) == a + b + 1 and all(len(X) == a and len(Y) == b for X, Y in out)
    return out
def worst(P):
    import math
    return max(abs(math.dist(P[i][0], P[j][0]) + math.dist(P[i][1], P[j][1]) - 1) for i in range(len(P)) for j in range(i))

# ---------------------------------------------------------------- main
def main():
    ok = True
    def say(n, v, t): nonlocal ok; ok &= bool(v); print('%-78s %s  %.1f s' % (n, 'ok' if v else 'FAILED', time.time() - t), flush=True)
    t = time.time(); C = load('family4.json'); say('Lemma 3: blocks (4,4q;4q+4) for all q >= 3, %d intervals of 1/q' % len(C), checkC(C), t)
    import random; rn = random.Random(1); t = time.time(); m = max(detcheck(rn.uniform(.05, .33), rn.uniform(.2, .6), rn.uniform(-.3, .5)) for _ in range(300))
    say('Lemma 3: formulas against the full 16 x 16 matrix, 300 random places, %.0e' % m, m < 1e-6, t)
    d3, d5 = load('block_3_5.json'), load('block_5_10.json')
    t = time.time(); say('Lemma 4: block (3,5;8) of radius 1/2', checkD(d3, 3, 5), t)
    t = time.time(); say('Lemma 4: block (5,10;15) of radius 1/2', checkD(d5, 5, 10), t)
    t = time.time(); bad = []
    def mut(c, f): c = json.loads(json.dumps(c)); f(c); return c
    n = len(C) // 2
    bad.append(checkC(C[:n] + C[n + 1:])); bad.append(checkC(C[1:])); bad.append(checkC(C[:-1]))
    for i in (0, n, len(C) - 1):
        for col in (2, 3): bad.append(checkC(mut(C, lambda c: c[i].__setitem__(col, str(Fr(c[i][col]) + Fr(1, 50))))))
    for c, k, be in ((d3, 3, 5), (d5, 5, 10)):
        i, a = c['free'][1]
        def shift(c, i=i, a=a): c['p'][i][a] = str(Fr(c['p'][i][a]) + Fr(1, 10 ** 9))
        def dup(c): c['free'][1] = c['free'][2]
        def twin(c): c['p'][0] = c['p'][1]
        def big(c): c['R'] = '208/1000'
        def wrongR(c): c['R'] = str(Fr(c['R']) + Fr(1, 10 ** 9))
        def drop(c): c['p'].pop()
        bad += [checkD(mut(c, f), k, be) for f in (shift, dup, twin, big, drop, wrongR)]
    say('controls: %d damaged certificates are refused' % len(bad), not any(bad), t)
    t = time.time(); m = max((worst(points(a, b)), a, b) for a in range(1, 13) for b in range(1, 41)); say('points for a <= 12, b <= 40, largest error %.1e at (%d,%d)' % m, m[0] < 1e-12, t)
    for a, b in ((28, 40), (29, 39), (28, 41), (30, 47), (40, 28), (45, 45), (60, 100), (100, 150), (20, 145), (6, 200)):
        t = time.time(); e = worst(points(a, b)); say('points for (%d,%d): %d points, largest error %.1e' % (a, b, a + b + 1, e), e < 1e-12, t)
    print('ALL CHECKS PASSED' if ok else 'SOMETHING FAILED'); return 0 if ok else 1

if __name__ == '__main__':
    if len(sys.argv) == 3: a, b = int(sys.argv[1]), int(sys.argv[2]); print('(%d,%d): %d points, blocks %s, largest error %.2e' % (a, b, a + b + 1, recipe(min(a, b), max(a, b)), worst(points(a, b))))
    else: sys.exit(main())
