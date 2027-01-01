#!/usr/bin/env python3
"""Independent check of the certified inequality of Lemma 5.1 of the paper for certificate.txt.

Written from the mathematical statement of the paper, separately from verify.py
and integer_check.py, and organised differently:

* time: every knot interval [a,b] is cut into 4 pieces, and a piece is bisected
  (up to 12 times) until the bound below holds.  On a piece the scalar coefficients
  are enclosed from their values at the two ends of the piece (each is a monotone
  function of t), evaluated in 256-bit ball arithmetic; t q_t + (2-t) q is a
  quadratic in t whose maximum on the piece is computed exactly; elsewhere q(t) is
  enclosed by q_a + [s0,s1](q_b - q_a).  No interpolation allowance is used;
* gain: G(t, x H(t))/t >= G(t0, x H(t0))/t0 on [t0,t1], with e^w replaced by its
  Taylor polynomial of degree 8;
* space: all polynomials in (x,y) are formed exactly (rational arithmetic) in the
  tensor Bernstein basis of degree (NX, NY) = (16, 16); a polynomial on [0,1]^2 is
  at most its largest coefficient;
* controls: for each Bernstein coefficient the maximum over z in [0,1] is taken in
  closed form; the result is a concave function of p in (0,2], bounded by its
  tangent at a point p0 chosen numerically (every p0 gives a valid bound).

Requires python-flint (pip install python-flint).  Usage:
    python3 independent_check.py [certificate.txt] [--eps 1/2500] [--nx 16] [--ny 16]
Environment variable RANGE=i:j restricts the check to knot intervals i..j-1.
Prints PASS and the largest upper bound found, or stops with FAIL at the first failure.
"""
import sys
from pathlib import Path
from fractions import Fraction
from math import comb, factorial
from flint import arb, fmpq, fmpq_mat, arb_mat, ctx

ctx.prec = 256

args = sys.argv[1:]
path = str(Path(__file__).with_name('certificate.txt'))
EPS = fmpq(1, 2500)
NX, NY, K = 16, 16, 8          # Bernstein degrees, Taylor degree of exp in the gain
i = 0
while i < len(args):
    if args[i] == '--eps':
        fr = Fraction(args[i + 1]); EPS = fmpq(fr.numerator, fr.denominator); i += 2
    elif args[i] == '--nx':
        NX = int(args[i + 1]); i += 2
    elif args[i] == '--ny':
        NY = int(args[i + 1]); i += 2
    else:
        path = args[i]; i += 1
assert NY >= 7 and NX >= K + 1


def fail(*msg):
    raise SystemExit('FAIL: ' + ' '.join(map(str, msg)))


# ---------------------------------------------------------------- certificate
rows = []
for line in open(path):
    if line.strip():
        vals = [int(v) for v in line.split()]
        if len(vals) != 37:
            fail('row length')
        rows.append(vals)
SCALE = 10 ** 12
knots = [fmpq(r[0], SCALE) for r in rows]
coef = [[[r[1 + 6 * j + k] for k in range(6)] for j in range(6)] for r in rows]   # integers, times 1e-12

# structural conditions: q = 0 at the first knot (< 1/10), q = 8/25 at the last knot (= 14),
# knots increasing, and coefficientwise q >= 0, q_x <= 0, q_y >= 0 (each row, hence every convex combination)
if not (0 < knots[0] < fmpq(1, 10)) or any(c != 0 for row in coef[0] for c in row):
    fail('first row')
if knots[-1] != 14 or any(c != 32 * SCALE // 100 for row in coef[-1] for c in row) or 32 * SCALE % 100:
    fail('last row')
for n in range(len(rows) - 1):
    if not knots[n] < knots[n + 1]:
        fail('knots not increasing', n)
for n, c in enumerate(coef):
    for j in range(6):
        for k in range(6):
            if c[j][k] < 0:
                fail('q<0', n)
            if j < 5 and c[j + 1][k] - c[j][k] > 0:
                fail('q_x>0', n)
            if k < 5 and c[j][k + 1] - c[j][k] < 0:
                fail('q_y<0', n)

# ---------------------------------------------------------------- exact Bernstein linear algebra
def mat(rows_, cols_, f):
    return fmpq_mat(rows_, cols_, [f(r, c) for r in range(rows_) for c in range(cols_)])


def elev(m, M):       # degree m -> M
    return mat(M + 1, m + 1, lambda I, i: fmpq(comb(m, i) * comb(M - m, I - i), comb(M, I)) if 0 <= I - i <= M - m else 0)


def deriv(m):         # p -> p', degree m -> m-1
    return mat(m, m + 1, lambda i, j: m if j == i + 1 else (-m if j == i else 0))


def mulx(m):          # p -> x p, degree m -> m+1
    return mat(m + 2, m + 1, lambda I, i: fmpq(i + 1, m + 1) if I == i + 1 else 0)


def mul1mx(m):        # p -> (1-x) p, degree m -> m+1
    return mat(m + 2, m + 1, lambda I, i: fmpq(m + 1 - i, m + 1) if I == i else 0)


def kron(A, B):
    ra, ca, rb, cb = A.nrows(), A.ncols(), B.nrows(), B.ncols()
    return mat(ra * rb, ca * cb, lambda r, c: A[r // rb, c // cb] * B[r % rb, c % cb])


EX, EY = elev(5, NX), elev(5, NY)
maps = {
    'Q':   kron(EX, EY),
    'QX':  kron(elev(4, NX) * deriv(5), EY),
    'XQX': kron(elev(5, NX) * mulx(4) * deriv(5), EY),
    'OMXQX': kron(elev(5, NX) * mul1mx(4) * deriv(5), EY),
    'YQY': kron(EX, elev(5, NY) * mulx(4) * deriv(5)),
    'W0':  kron(EX, elev(5, NY) * mul1mx(4) * deriv(5)),
    'W1':  kron(EX, elev(6, NY) * mul1mx(5) * mulx(4) * deriv(5)),
}
maps['W2'] = maps['W1'] + kron(EX, elev(7, NY) * mul1mx(6) * mulx(5) * mulx(4) * deriv(5))
NC = (NX + 1) * (NY + 1)
Y1 = arb_mat(NC, 1, [arb(fmpq(J, NY)) for I in range(NX + 1) for J in range(NY + 1)])   # the polynomial y
Cmat = fmpq_mat(36, len(rows), [fmpq(coef[n][j][k], SCALE) for j in range(6) for k in range(6) for n in range(len(rows))])
poly = {name: M * Cmat for name, M in maps.items()}        # exact, column n = polynomial for row n


def column(name, n):
    P = poly[name]
    return arb_mat(NC, 1, [arb(P[r, n]) for r in range(NC)])


# ---------------------------------------------------------------- scalar functions at exact points
def scal(t):
    t = arb(t)
    e = (-t).exp()
    g, s, term = {}, arb(0), arb(1)
    for j in range(1, 6):
        s += term
        g[j] = 1 - e * s
        term = term * t / j
    H = 2 * g[3] / g[2]
    D = t * t / (24 * g[4]).sqrt() - 1
    return dict(e=e, g=g, H=H, D=D, r5=g[5] / g[4], u=1 - g[1] / t, v=(1 - 2 * g[1] / t + 2 * g[2] / (t * t)) / 4)


def hull(lo, hi):
    return lo.union(hi)


# monotonicity (see the paper): e^{-t} decreases; g_j, H, D, g5/g4, u, v increase
def enclose(s0, s1):
    return dict(e=hull(s1['e'], s0['e']), g={j: hull(s0['g'][j], s1['g'][j]) for j in range(1, 6)},
                H=hull(s0['H'], s1['H']), D=hull(s0['D'], s1['D']), r5=hull(s0['r5'], s1['r5']),
                uL=s0['u'].lower(), vU=s1['v'].upper())


def gain_poly(t0, H0):
    # lower bound for G(t0, x H0)/t0 as a polynomial in x; G(t,h) = e^{h/2}(1+(t-h)/2) - 1.
    # e^w >= sum_{k<=K} w^k/k! for w >= 0 and the factor (1 + t0/2 - w) is >= 0 since w = x H0/2 <= t0/2.
    c = H0.lower() / 2
    t0 = arb(t0)
    m = [arb(0)] * (K + 2)
    m[0] = t0 / 2
    for k in range(1, K + 1):
        m[k] = c ** k * ((1 + t0 / 2) / factorial(k) - arb(1) / factorial(k - 1))
    m[K + 1] = -(c ** (K + 1)) / factorial(K)
    B = [sum((m[k] * fmpq(comb(I, k), comb(NX, k)) for k in range(min(I, K + 1) + 1)), arb(0)) for I in range(NX + 1)]
    return arb_mat(NC, 1, [B[I] / t0 for I in range(NX + 1) for J in range(NY + 1)])


# ---------------------------------------------------------------- maximisation over the controls
def control_bound(Z, q, G, uL, vU):
    """Rigorous upper bound of  max_{0<p<=2, 0<=z<=1}  Z z - 2 q z^2/p + G p/F(p),  F = 1 - uL p + vU p^2,
    for exact Z, q >= 0, G (arb).  Uses: m(p) = max_z(...) is concave in p, p/F convex (checked per piece)."""
    Zf, qf, Gf = float(Z.mid()), float(q.mid()), float(G.mid())
    if G > 0:
        # only possible through rounding when the true coefficient is ~0; m and p/F are increasing in p
        if not Z > 0:
            m2 = arb(0)
        elif q == 0:
            m2 = Z
        else:
            m2 = (Z * Z * 2 / (8 * q)) if 2 <= 4 * q / Z else ((Z - q) if 2 >= 4 * q / Z else
                                                              (Z * Z * 2 / (8 * q)).union(Z - q))
        return m2 + G * 2 / (1 - 2 * uL + 4 * vU)
    if not Z > 0:
        return arb(0)                      # z = 0 is optimal, and G p/F <= 0
    if q == 0:
        return Z                           # sup attained as p -> 0 with z = 1
    # numerically locate the maximiser of Psi(p) = m(p) + G p/F(p) (concave) by bisection on Psi'
    uf, vf = float(uL.mid()), float(vU.mid())

    def dpsi(p):
        ps = 4 * qf / Zf
        dm = Zf * Zf / (8 * qf) if p <= ps else 2 * qf / (p * p)
        F = 1 - uf * p + vf * p * p
        return dm + Gf * (1 - vf * p * p) / (F * F)
    if dpsi(2.0) >= 0:
        p0 = 2.0
    else:
        lo, hi = 0.0, 2.0
        for _ in range(60):
            mid = (lo + hi) / 2
            if dpsi(mid) > 0:
                lo = mid
            else:
                hi = mid
        p0 = max(lo, 1e-300)
    P = arb(fmpq(*p0.as_integer_ratio()))
    pstar = 4 * q / Z
    if P < pstar:
        m, dm = Z * Z * P / (8 * q), Z * Z / (8 * q)
    elif P > pstar:
        m, dm = Z - 2 * q / P, 2 * q / (P * P)
    else:                                   # ball overlaps the switching point: take both (C^1 junction)
        m = (Z * Z * P / (8 * q)).union(Z - 2 * q / P)
        dm = (Z * Z / (8 * q)).union(2 * q / (P * P))
    F = 1 - uL * P + vU * P * P
    psi = m + G * P / F
    dpsi0 = dm + G * (1 - vU * P * P) / (F * F)
    bound = psi + max_arb(-P * dpsi0, (2 - P) * dpsi0)
    return bound


def max_arb(a, b):
    return a if a.upper() >= b.upper() else b


# ---------------------------------------------------------------- main loop
MAXDEPTH = 12          # a knot interval may be cut into at most 4 * 2^12 pieces


def interval_data(n):
    a, b = knots[n], knots[n + 1]
    h = b - a
    cols = {name: (column(name, n), column(name, n + 1) - column(name, n)) for name in poly}
    # t q_t + (2 - t) q(t) with t = a + s h, q = qa + s dq  is the quadratic  A + B s + C s^2  (exact rationals)
    P = poly['Q']
    quad = []
    for r in range(NC):
        qa, dq = P[r, n], P[r, n + 1] - P[r, n]
        quad.append((a * dq / h + (2 - a) * qa, (3 - a) * dq - h * qa, -h * dq))
    return dict(a=a, b=b, cols=cols, quad=quad)


def quad_max(A, B, C, s0, s1):
    f0, f1 = A + B * s0 + C * s0 * s0, A + B * s1 + C * s1 * s1
    m = f0 if f0 > f1 else f1
    if C < 0:
        sv = -B / (2 * C)
        if s0 < sv < s1:
            fv = A - B * B / (4 * C)
            if fv > m:
                m = fv
    return m


def check_piece(n, dat, s0, s1, S0, S1):
    a, b = dat['a'], dat['b']
    t0, t1 = a + (b - a) * s0, a + (b - a) * s1
    E = enclose(S0, S1)
    uL, vU = E['uL'], E['vU']
    # convexity of p/F and positivity of F on [0,2] for F = 1 - uL p + vU p^2
    if not (4 * vU < 1 and uL > 4 * vU and 1 - 2 * uL + 4 * vU > 0 and uL - 6 * vU + 8 * vU * vU > 0):
        fail('F conditions', n, float(s0))
    T = hull(arb(t0), arb(t1))
    S = hull(arb(s0), arb(s1))
    e, g, H, D = E['e'], E['g'], E['H'], E['D']
    tH = T / H
    mH = (tH - 1) * e * T * T / g[2]
    mD = (2 * (1 + 1 / D) * E['r5']).lower()   # -m_D (1-z) y q_y <= -mD_lower (1-z) y q_y
    v0, v1, v2 = 2 * g[1] / D, 6 * e * D, 2 * e * D * D
    Dt = D / T
    cols = dat['cols']
    Qs = cols['Q'][0] + cols['Q'][1] * S
    QXs = cols['QX'][0] + cols['QX'][1] * S
    XQXs = cols['XQX'][0] + cols['XQX'][1] * S
    OMXQXs = cols['OMXQX'][0] + cols['OMXQX'][1] * S
    YQYs = cols['YQY'][0] + cols['YQY'][1] * S
    W0s = cols['W0'][0] + cols['W0'][1] * S
    W1s = cols['W1'][0] + cols['W1'][1] * S
    W2s = cols['W2'][0] + cols['W2'][1] * S
    QUAD = arb_mat(NC, 1, [arb(quad_max(A, B, C, s0, s1)) for (A, B, C) in dat['quad']])
    PG = gain_poly(t0, S0['H'])
    C0 = QUAD + Y1 * Dt - PG - XQXs * mH - YQYs * mD
    Z1 = Qs * 2 + YQYs * mD + W0s * v0 + W1s * v1 + W2s * v2
    Gm = (QXs * (tH - 1) + OMXQXs) * e          # e^{-t} (t/H - x) q_x = e^{-t}((t/H-1) q_x + (1-x) q_x)
    worst = None
    for r in range(NC):
        c0 = C0[r, 0].upper()
        zz = Z1[r, 0].upper()
        qq = Qs[r, 0].lower()
        qq = qq if qq > 0 else arb(0)
        gg = Gm[r, 0].upper()
        val = (c0 + control_bound(zz, qq, gg, uL, vU)).upper()
        if worst is None or val > worst:
            worst = val
    return worst


SC = {}


def scal_cached(t):
    if t not in SC:
        if len(SC) > 50000:
            SC.clear()
        SC[t] = scal(t)
    return SC[t]


def main(first=0, last=None):
    worst_all, pieces, deepest = None, 0, 0
    last = len(rows) - 1 if last is None else last
    for n in range(first, last):
        dat = interval_data(n)
        a, b = dat['a'], dat['b']
        stack = [(fmpq(j, 4), fmpq(j + 1, 4), 0) for j in range(4)]
        while stack:
            s0, s1, d = stack.pop()
            w = check_piece(n, dat, s0, s1, scal_cached(a + (b - a) * s0), scal_cached(a + (b - a) * s1))
            if w < -EPS:
                pieces += 1
                deepest = max(deepest, d)
                if worst_all is None or w > worst_all:
                    worst_all = w
            elif d >= MAXDEPTH:
                fail('interval', n, float(a), float(b), 'piece', float(s0), float(s1), 'bound', float(w))
            else:
                sm = (s0 + s1) / 2
                stack += [(s0, sm, d + 1), (sm, s1, d + 1)]
    print('PASS: residual < -%s on knot intervals %d..%d of %d; %d accepted time pieces, deepest bisection %d; '
          'largest upper bound %.6e' % (EPS, first, last - 1, len(rows) - 1, pieces, deepest, float(worst_all)))


if __name__ == '__main__':
    import os
    rng = os.environ.get('RANGE')
    if rng:
        f, l = map(int, rng.split(':'))
        main(f, l)
    else:
        main()
