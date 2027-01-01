#!/usr/bin/env python3
"""Independent check of certificates.json for the paper
"The sixth Busemann-Petty problem in dimensions up to thirteen".

This file is the referees' own code, written from the texts of the two notes
and not from the authors' checkers: one part for 3 <= n <= 12 and one for n = 13.
Cleaning: the modules are merged into one file, clashing
names of the second part carry the suffix _d5, the moment profiles and the
rational y are read from the record instead of the referees' copies of them,
the referees' silent overrides of stored numbers became assertions, and a
coverage test per dimension was added.  Methods differ from verify.py:
Fractions and sympy root isolation / integer Bernstein for the first part,
Arb root isolation and exact LDL^T pivots for the second, mpmath intervals for
the entropy lemma and the moment profiles of the second part.

Usage:  python independent_check.py [certificates.json] [n ...]
Needs python-flint, mpmath and sympy. Do not run it with -O: the checks are assertions.
"""
import json
import math
import sys
import time
from fractions import Fraction
from fractions import Fraction as Fr
from math import comb, gcd
from pathlib import Path

import mpmath
import sympy
from flint import arb, ctx, fmpq, fmpq_poly, fmpz, fmpz_poly
from mpmath import iv

iv.dps = 60
mpmath.mp.dps = 60

# ============================================================================
# Exact polynomial toolkit (first referee)
# ============================================================================

def P(*c):
    return norm([Fr(x) for x in c])
def norm(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p
def add(p, q):
    n = max(len(p), len(q))
    return norm([(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)])
def sub(p, q):
    return add(p, scal(-1, q))
def scal(c, p):
    c = Fr(c)
    return norm([c * x for x in p])
def mul(p, q):
    if not p or not q:
        return []
    r = [Fr(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                r[i + j] += a * b
    return norm(r)
def pw(p, k):
    r = [Fr(1)]
    for _ in range(k):
        r = mul(r, p)
    return r
def mono(k, c=1):
    return norm([Fr(0)] * k + [Fr(c)])
def ev(p, x):
    r = Fr(0)
    for c in reversed(p):
        r = r * x + c
    return r
def deriv(p):
    return norm([i * p[i] for i in range(1, len(p))])
def deg(p):
    return len(p) - 1
def compose_affine(p, a, b):
    """p(a + b t)"""
    r = []
    base = [Fr(a), Fr(b)]
    for c in reversed(p):
        r = add(mul(r, base), [c]) if r else norm([c])
    return r
def divmod_(p, q):
    p = list(p); q = norm(q)
    out = [Fr(0)] * max(0, len(p) - len(q) + 1)
    while len(norm(p)) >= len(q) and norm(p):
        p = norm(p)
        k = len(p) - len(q)
        c = p[-1] / q[-1]
        out[k] = c
        p = sub(p, mul(mono(k, c), q))
    return norm(out), norm(p)
def deflate1(p):
    """divide by (r-1)^2 exactly"""
    q, r = divmod_(p, P(1, -2, 1))
    assert not r, "no double zero at 1"
    return q
def bernstein(p, lo, hi, d=None):
    q = compose_affine(p, lo, Fr(hi) - Fr(lo))
    if d is None:
        d = max(deg(q), 0)
    assert deg(q) <= d
    c = q + [Fr(0)] * (d + 1 - len(q))
    return [sum(Fr(comb(i, j), comb(d, j)) * c[j] for j in range(i + 1)) for i in range(d + 1)]

_r = sympy.Symbol('r')
def to_sympy(p):
    return sympy.Poly([sympy.Rational(c.numerator, c.denominator) for c in reversed(p)] if p else [0], _r, domain='QQ')
def nroots(p, lo, hi):
    """number of distinct real roots in the closed interval [lo, hi]"""
    sp = to_sympy(p)
    if sp.is_zero:
        raise ValueError("zero polynomial")
    return sp.count_roots(sympy.Rational(Fr(lo).numerator, Fr(lo).denominator), sympy.Rational(Fr(hi).numerator, Fr(hi).denominator))
def negative_on(p, lo, hi):
    """certify p<0 on [lo,hi] by root counting + one sample"""
    if not p:
        return False
    if nroots(p, lo, hi) != 0:
        return False
    return ev(p, (Fr(lo) + Fr(hi)) / 2) < 0
def positive_on(p, lo, hi):
    return negative_on(scal(-1, p), lo, hi)
def root_isolation(p, lo, hi, eps=Fr(1, 10**12)):
    """rational isolating intervals (closed) for the distinct real roots of p in [lo,hi]"""
    sp = to_sympy(p)
    res = []
    for (a, b), mult in sp.intervals(inf=sympy.Rational(Fr(lo).numerator, Fr(lo).denominator),
                                      sup=sympy.Rational(Fr(hi).numerator, Fr(hi).denominator), eps=sympy.Rational(eps.numerator, eps.denominator)):
        res.append((Fr(int(a.p), int(a.q)), Fr(int(b.p), int(b.q))))
    return sorted(res)
def sign_regions(p, lo, hi):
    """closed subintervals (over-approximations, rational) of [lo,hi] covering {p >= 0}, and the set {p<=0} likewise."""
    lo, hi = Fr(lo), Fr(hi)
    if not p:
        return [(lo, hi)], [(lo, hi)]
    roots = root_isolation(p, lo, hi)
    cuts = [lo] + [x for iv_ in roots for x in iv_] + [hi]
    # build alternating list: segments between root intervals have constant sign
    pos, neg = [], []
    pts = [lo]
    for (a, b) in roots:
        pts += [a, b]
    pts.append(hi)
    # segments [pts[0],pts[1]], root-interval [pts[1],pts[2]], segment [pts[2],pts[3]] ...
    segs = []
    for i in range(0, len(pts) - 1, 2):
        segs.append((pts[i], pts[i + 1], 'seg'))
        if i + 2 < len(pts):
            segs.append((pts[i + 1], pts[i + 2], 'root'))
    for (a, b, kind) in segs:
        if kind == 'root':
            pos.append((a, b)); neg.append((a, b))
        else:
            if a == b:
                continue
            m = (a + b) / 2
            s = ev(p, m)
            (pos if s > 0 else neg).append((a, b))
            if s == 0:
                pos.append((a, b))
    return merge(pos), merge(neg)
def merge(ivs):
    ivs = sorted(ivs)
    out = []
    for a, b in ivs:
        if out and a <= out[-1][1]:
            out[-1] = (out[-1][0], max(out[-1][1], b))
        else:
            out.append((a, b))
    return out
def ldl_pd(M):
    """exact LDL^T test of positive definiteness for a symmetric Fraction matrix (list of lists)"""
    n = len(M)
    A = [[Fr(x) for x in row] for row in M]
    for i in range(n):
        for j in range(n):
            assert A[i][j] == A[j][i], "not symmetric"
    for k in range(n):
        piv = A[k][k]
        if piv <= 0:
            return False
        for i in range(k + 1, n):
            f = A[i][k] / piv
            for j in range(k + 1, n):
                A[i][j] -= f * A[k][j]
    return True
def matmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def transpose(A):
    return [list(r) for r in zip(*A)]

# ---------- fast exact sign certification via integer Bernstein coefficients (own implementation)
def to_int_poly(p):
    den = 1
    for c in p:
        den = den * c.denominator // gcd(den, c.denominator)
    return [int(c * den) for c in p]
def _shift_signs(ip, a, c, D):
    """signs-proportional Bernstein coefficients of p((a+ct)/D) on t in [0,1]; ip integer coeffs low->high"""
    d = len(ip) - 1
    # integer poly q(t) = D^d p((a+ct)/D) by Horner in y=a+ct
    res = [ip[d]]
    Dp = 1
    for i in range(d - 1, -1, -1):
        Dp *= D
        # res = res*(a+ct) + ip[i]*D^{d-i}
        new = [0] * (len(res) + 1)
        for j, v in enumerate(res):
            new[j] += v * a
            new[j + 1] += v * c
        new[0] += ip[i] * Dp
        res = new
    # Bernstein-proportional: coefficient of s^i in sum_j q_j s^j (1+s)^(d-j)
    q = res + [0] * (d + 1 - len(res))
    # reverse, Taylor shift by 1, reverse:  (1+s)^d q(s/(1+s)) = s^d * rq(1 + 1/s) ... use direct formula
    # rev(x) = x^d q(1/x) ; rev(1+s) = (1+s)^d q(1/(1+s)); we need (1+s)^d q(s/(1+s)) = coefficients reversed of rev(1+s)?
    # simpler: e_i = sum_j q_j C(d-j, i-j)
    e = [0] * (d + 1)
    for j in range(d + 1):
        if q[j]:
            cj = q[j]
            binom = 1
            for i in range(j, d + 1):
                e[i] += cj * binom
                binom = binom * (d - i) // (i - j + 1) if i < d else binom
    return e
def certify_sign(p, lo, hi, sign=-1, maxdepth=40, _depth=0):
    """certify sign*p > 0 on closed [lo,hi] (rational endpoints) by Bernstein bisection; returns number of leaves or raises"""
    p = norm(p)
    if not p:
        raise AssertionError("zero polynomial")
    ip = to_int_poly(p)
    lo, hi = Fr(lo), Fr(hi)
    stack = [(lo, hi, 0)]
    leaves = 0
    while stack:
        u, v, dep = stack.pop()
        D = u.denominator * v.denominator // gcd(u.denominator, v.denominator)
        a = int(u * D); c = int((v - u) * D)
        e = _shift_signs(ip, a, c, D)
        if all(sign * x > 0 for x in e):
            leaves += 1
            continue
        if dep >= maxdepth:
            raise AssertionError(("sign not certified", float(u), float(v)))
        m = (u + v) / 2
        stack += [(u, m, dep + 1), (m, v, dep + 1)]
    return leaves

def negative_on_fast(p, lo, hi, maxdepth=30):
    try:
        certify_sign(p, lo, hi, -1, maxdepth)
        return True
    except AssertionError:
        return False

# ============================================================================
# The entropy lemma (first referee)
# ============================================================================
def entropy_check(stored):
    """(A.1), (A.2) and h_0 by mpmath interval arithmetic.
    The referee's constants are compared with those stored in certificates.json."""
    C = Fr(1389, 10000); d = Fr(5848, 10000); D0 = Fr(783, 100000); B = Fr(18147, 100000); eta = Fr(12247, 1000000)
    assert [Fr(stored[k]) for k in ("c", "d", "D0", "B", "eta")] == [C, d, D0, B, eta], "stored entropy constants"
    def I(q):  # exact rational -> interval
        q = Fr(q)
        return iv.mpf([mpmath.mpf(q.numerator) / q.denominator, mpmath.mpf(q.numerator) / q.denominator]) if False else iv.mpf(q.numerator) / iv.mpf(q.denominator)

    iC, id_, iD0, iB, ieta = map(I, (C, d, D0, B, eta))

    def lt(x, y):  # certified x < y for intervals
        return (x - y).b < 0

    # ---------- (T3): 1/2 log(a^2+v/3) <= C(v+a^2-1)+d(a-1)+D0 for a>=1, v>=0
    t = 1 / (6 * iC)                       # a^2 + v/3 at the v-maximiser
    assert t.a > 1
    phi1_at_1 = iv.log(t) / 2 - iC * (3 * t - 3)   # v*=3(t-1) at a=1
    r0 = (iv.sqrt(id_ * id_ + 8 * iC) - id_) / (4 * iC)
    assert r0.a > iv.sqrt(t).b                      # concave branch maximiser lies beyond the junction
    phi2_at_r0 = iv.log(r0) - iC * (r0 * r0 - 1) - id_ * (r0 - 1)
    margins = (float((iD0 - phi1_at_1).a), float((iD0 - phi2_at_r0).a))
    assert lt(phi1_at_1, iD0) and lt(phi2_at_r0, iD0)

    # ---------- (T4)
    xs = [Fr(0), Fr(8, 100), Fr(25, 100), Fr(50, 100), Fr(80, 100), Fr(1), Fr(150, 100), Fr(2), Fr(3), Fr(4)]
    ws = [Fr(254248, 10**6), Fr(365123, 10**6), Fr(476913, 10**6), Fr(600668, 10**6), Fr(729678, 10**6),
          Fr(811045, 10**6), Fr(1009007, 10**6), Fr(1199330, 10**6), Fr(1745, 1000), Fr(2205, 1000)]
    assert [Fr(x) for x in stored["nodes"]] == xs and [Fr(x) for x in stored["values"]] == ws, "stored weight table"
    seg = []  # (lo, hi, a, b, kF) with w=a+bx, F(x)=a^2x+abx^2+b^2x^3/3 + kF
    Facc = Fr(0)
    for i in range(9):
        lo, hi = xs[i], xs[i + 1]
        b = (ws[i + 1] - ws[i]) / (hi - lo); a = ws[i] - b * lo
        assert a > 0 and b > 0
        prim = lambda x: a * a * x + a * b * x * x + b * b * x ** 3 / 3
        kF = Facc - prim(lo)
        Facc = prim(hi) + kF
        seg.append([lo, hi, a, b, kF])
    # H(x) = g + a log x + b x on each segment, continuous, H(1)=0 ; g's are transcendental -> intervals
    g = [None] * 9
    g[5] = -I(seg[5][3])            # a5 log 1 + b5*1 + g5 = 0
    for i in range(5, 8):           # continuity at xs[i+1]
        x = I(xs[i + 1])
        g[i + 1] = g[i] + I(seg[i][2]) * iv.log(x) + I(seg[i][3]) * x - I(seg[i + 1][2]) * iv.log(x) - I(seg[i + 1][3]) * x
    for i in range(4, -1, -1):
        x = I(xs[i + 1])
        g[i] = g[i + 1] + I(seg[i + 1][2]) * iv.log(x) + I(seg[i + 1][3]) * x - I(seg[i][2]) * iv.log(x) - I(seg[i][3]) * x

    def parts(i, x):
        lo, hi, a, b, kF = seg[i]
        a, b, kF = I(a), I(b), I(kF)
        H = g[i] + a * iv.log(x) + b * x
        G = a * a + a * b * x + b * b * x * x / 3 + kF / x
        w = a + b * x
        return H, G, w

    def J(i, x):  # LHS - RHS + B
        H, G, w = parts(i, x)
        return iC * (x * x - 1) + id_ * (x - 1) - iv.log(x) - H * H + G / 2 - ieta * H

    def xJp(i, x):
        H, G, w = parts(i, x)
        return 2 * iC * x * x + id_ * x - 1 - (2 * H + ieta) * w + (w * w - G) / 2

    Lsmall = Fr(1, 10**6); Ubig = Fr(100)
    # near 0: for x<=L, xJ' >= -1-(2H(L)+eta)a  (w>=a, G<=w^2, H<=H(L)<-eta/2)
    HL, _, _ = parts(0, I(Lsmall))
    assert (2 * HL + ieta).b < 0
    assert (-1 - (2 * HL + ieta) * I(seg[0][2])).a > 0
    # tail x>=U on last segment: 2H+eta > 2bx  needs 2g+eta+2a log U>0; then xJ'/x^2 <= 2C-5b^2/3+(d+ab/2)/x+|kF|/(2x^3)
    a8, b8, k8 = I(seg[8][2]), I(seg[8][3]), I(seg[8][4])
    assert (2 * g[8] + ieta + 2 * a8 * iv.log(I(Ubig))).a > 0
    kabs = abs(seg[8][4])
    assert (2 * iC - 5 * b8 * b8 / 3 + (id_ + a8 * b8 / 2) / I(Ubig) + I(kabs) / (2 * I(Ubig) ** 3)).b < 0

    # compact part by bisection with mean value enclosure
    count = 0
    for i in range(9):
        lo = max(seg[i][0], Lsmall); hi = seg[i][1] if i < 8 else Ubig
        stack = [(lo, hi)]
        while stack:
            u, v = stack.pop(); count += 1
            assert count < 3_000_000
            c = (u + v) / 2; r = (v - u) / 2
            X = iv.mpf([mpmath.mpf(u.numerator) / u.denominator, mpmath.mpf(v.numerator) / v.denominator])
            # enlarge the interval outward by one ulp-ish to be safe about decimal->binary conversion
            X = iv.mpf([X.a * (1 - mpmath.mpf(10) ** -50), X.b * (1 + mpmath.mpf(10) ** -50)])
            val = J(i, I(c)) + (xJp(i, X) / X) * iv.mpf([-1, 1]) * I(r)
            if lt(val, iB):
                continue
            assert v - u > Fr(1, 2**60), ("stuck", i, float(u), float(v))
            stack += [(u, c), (c, v)]

    # volume bound exp(h0 n) Gamma(1+n/2)/(pi(n+2))^(n/2), h0 = log(2 pi e)/2 - B - D0
    h0 = iv.log(2 * iv.pi * iv.e) / 2 - iB - iD0
    return margins, count, h0


# ============================================================================
# Records with 3 <= n <= 12 (first referee)
# ============================================================================
iv.dps = 50

def Y_interval(n):
    """Y = kappa_n/(2 kappa_{n-1}) = int_0^1 (1-v^2)^{(n-1)/2} dv"""
    m = n - 1
    if m % 2 == 0:
        val = iv.mpf(1); k = 2
        while k <= m:
            val = val * iv.mpf(k) / (k + 1); k += 2
        return val
    val = iv.pi / 4; k = 3
    while k <= m:
        val = val * iv.mpf(k) / (k + 1); k += 2
    return val

def radius_ok(n, l, H):
    Y = Y_interval(n)
    b = (n * Y - 1) / (n - 1)
    J = b ** 3 / 3 + (1 - b) * (b * b / n + 2 * b * (1 - b) / (n * (n + 1)) + 2 * (1 - b) ** 2 / (n * (n + 1) * (n + 2)))
    lo_ok = l * l * (n + 2) <= 3
    Hi = iv.mpf(H.numerator) / H.denominator
    hi_ok = (Hi * Hi * (n + 2) * J - Y).a > 0
    return lo_ok and hi_ok, float(((Y / ((n + 2) * J)) ** 0.5).b)

def chord_bound(n, l, H):
    return (H * H - l * l) / (l ** (-n) * (H * H - 1) + H ** (-n) * (1 - l * l))

def funk(n, j):
    """multiplier of equatorial average on degree j (even)"""
    r = Fr(1)
    for i in range(0, j, 2):       # r_{i+2} = -(i+1)/(n+i-1) r_i
        r *= Fr(-(i + 1), n + i - 1)
    return r

def lam(n, j):
    return j * (j + n - 2)

def F(x):
    return Fr(x)

def load(rec):
    g = lambda v: [Fr(x) for x in v]
    Q = [g(r) for r in rec['Q']]
    R = [g(r) for r in rec['R']]
    return Q, R

def quadform(Q, a, b):
    """sum_ij Q_ij a_i b_j for polynomial vectors a,b"""
    tot = []
    for i in range(len(a)):
        if not a[i]:
            continue
        inner = []
        for j in range(len(b)):
            if Q[i][j] and b[j]:
                inner = add(inner, scal(Q[i][j], b[j]))
        tot = add(tot, mul(a[i], inner))
    return tot

def _int_vec(c):
    den = 1
    for x in c:
        den = den * x.denominator // gcd(den, x.denominator)
    return [int(x * den) for x in c]

def bivariate_ok(pieces, Z, maxsplit=64):
    """pieces: list of (lo,hi,vec-of-polys); check phi(r)^T Z phi(t) >= 0 for all r,t by Bernstein control points.
    Each control vector is scaled by its own positive denominator (sign preserving); exact integer arithmetic."""
    Zi = _int_vec([x for row in Z for x in row])
    k = len(Z)
    Zi = [Zi[i * k:(i + 1) * k] for i in range(k)]
    splits = 1
    while splits <= maxsplit:
        ctrl = []
        for lo, hi, vec in pieces:
            d = max(max(deg(p) for p in vec), 0)
            for s in range(splits):
                a = lo + (hi - lo) * Fr(s, splits); b = lo + (hi - lo) * Fr(s + 1, splits)
                cols = [bernstein(p, a, b, d) if p else [Fr(0)] * (d + 1) for p in vec]
                for i in range(d + 1):
                    ctrl.append(_int_vec([c[i] for c in cols]))
        ZC = [[sum(Zi[i][j] * c[j] for j in range(k) if c[j]) for i in range(k)] for c in ctrl]
        ok = True
        for x in ZC:
            for c in ctrl:
                if sum(x[i] * c[i] for i in range(k)) < 0:
                    ok = False; break
            if not ok:
                break
        if ok:
            return splits, len(ctrl)
        splits *= 2
    return None, None

def max_parabola_negative(Mpoly, terms, A, lo, hi, a, deflate_at_one=False):
    """Certify  M + sum_i max_{y_i<=P_i} A(2 L_i y_i - a c_i y_i^2) < 0  on [lo,hi].
    terms: list of (Lpoly, Ppoly, c). All polys are already scaled consistently (M by s^2, L,P by s).
    max over y<=P of 2Ly - acy^2 is 2LP - acP^2 + (acP-L)^2/(ac) if acP-L>=0 else 2LP-acP^2."""
    base = Mpoly
    Ss = []
    for (L, Pp, c) in terms:
        base = add(base, scal(A, sub(scal(2, mul(L, Pp)), scal(a * c, mul(Pp, Pp)))))
        Ss.append((sub(scal(a * c, Pp), L), c))
    # partition [lo,hi] by sign regions of each S_i
    regions = [((lo, hi), ())]
    for idx, (S, c) in enumerate(Ss):
        pos, neg = sign_regions(S, lo, hi)
        new = []
        for (u, v), act in regions:
            for (p0, p1) in pos:
                a0, a1 = max(u, p0), min(v, p1)
                if a0 <= a1:
                    new.append(((a0, a1), act + (idx,)))
            for (p0, p1) in neg:
                a0, a1 = max(u, p0), min(v, p1)
                if a0 <= a1:
                    new.append(((a0, a1), act))
        regions = new
    for (u, v), act in regions:
        poly = base
        for idx in act:
            S, c = Ss[idx]
            poly = add(poly, scal(A / (a * c), mul(S, S)))
        if deflate_at_one and u <= 1 <= v:
            poly = deflate1(poly)
        if u == v:
            if not ev(poly, u) < 0:
                return False, (u, v, act)
            continue
        if not negative_on_fast(poly, u, v):
            return False, (float(u), float(v), act)
    return True, len(regions)

def check_record(rec, verbose=True):
    n = rec['n']; m = n - 1
    l, H, a, b = [Fr(x) for x in rec['range']]
    fourth = bool(rec.get('fourth'))
    Q, R = load(rec)
    p = len(R)
    out = {'n': n, 'a': a, 'b': b}
    ok, Hbound = radius_ok(n, l, H)
    assert ok, "radius bounds"
    # ---------------- spectral condition
    if not fourth:
        d = 3 + p
        assert Q[2][2] == -1
        def form(j, rho):
            Mx = [row[:] for row in Q]
            for i in range(p):
                for k in range(p):
                    Mx[3 + i][3 + k] += lam(n, j) * R[i][k]
            free = [i for i in range(d) if i != 2 and not (j == 2 and i == 1)]
            Lm = [[Fr(1) if (i == fcol) else (rho if (i == 2 and fcol == 0) else Fr(0)) for fcol in free] for i in range(d)]
            return matmul(transpose(Lm), matmul(Mx, Lm))
        assert ldl_pd(R)
        for j in range(2, 42, 2):       # explicit degrees (sanity, beyond what is needed)
            assert ldl_pd(form(j, funk(n, j))), ("spectral", j)
        # tail j>=8: concavity in rho (Q33=-1<0) and monotonicity in lambda (R psd): test (lambda_8, r_8) and (lambda_8, r_10)
        for rho in (funk(n, 8), funk(n, 10)):
            Mx = form(8, rho)
            assert ldl_pd(Mx), "tail"
        # check r_j in [r_10, r_8] for j>=8 : |r_j| decreasing, signs alternate
        assert all(abs(funk(n, j + 2)) < abs(funk(n, j)) for j in range(8, 60, 2))
    else:
        k2 = profile_two_lines(rec)[0]      # projection moment order k (2k-th moment)
        assert len(Q) == 7 and Q[5][5] == -1 and Q[6][6] < 0 and Q[5][6] == 0
        assert ldl_pd(R)
        def Kmult(j):
            r = Fr(1)
            for i in range(0, j // 2):
                r *= Fr(2 * k2 - 2 * i, n + 2 * k2 + 2 * i)
            return r
        jstar = max(8, 2 * k2 + 2)
        def form4(j_lam, rho, kap, deg2):
            Mx = [row[:] for row in Q]
            for i in range(2):
                for kk in range(2):
                    Mx[3 + i][3 + kk] += lam(n, j_lam) * R[i][kk]
            free = [0, 1, 2, 3, 4] if not deg2 else [0, 2, 3, 4]
            Lm = []
            for i in range(7):
                row = []
                for fc in free:
                    if i < 5:
                        row.append(Fr(1) if i == fc else Fr(0))
                    elif i == 5:
                        row.append(rho if fc == 0 else Fr(0))
                    else:
                        row.append(kap if fc == 2 else Fr(0))
                Lm.append(row)
            return matmul(transpose(Lm), matmul(Mx, Lm))
        for j in range(2, 60, 2):
            assert ldl_pd(form4(j, funk(n, j), Kmult(j), j == 2)), ("spectral4", j)
        for j in range(jstar, 200, 2):
            assert Kmult(j) == 0
        assert ldl_pd(form4(jstar, funk(n, jstar), Fr(0), False)) and ldl_pd(form4(jstar, funk(n, jstar + 2), Fr(0), False))
    # ---------------- building blocks (polynomials in r)
    r = P(0, 1)
    T = scal(Fr(1, 2), sub(mono(n + 2), mono(n)))
    Bf = add(sub(mono(m), mono(n)), T)
    Cf = add(sub(P(1), mono(n)), scal(n, T))
    off = rec['offset']
    if off is None:
        assert not fourth
        cpar = None
        pieces = [(l, H, sub(P(1), r))]          # s*r = 1 - r
        s0 = 1 / H - 1
    else:
        cpar = 1 + Fr(off)
        assert 1 < cpar < 1 / l
        pieces = [(l, 1 / cpar, sub(P(1), scal(cpar, r))), (1 / cpar, H, [])]
        s0 = Fr(0)
    kvec = rec['k']
    f = [Fr(x) for x in rec['f']]
    uws = [[Fr(x) for x in uw] for uw in rec['uw']]
    assert uws[0][1] == uws[1][1]
    if fourth:
        k2, Y0p, U0p, slope, intercept = profile_two_lines(rec)
        Dk = mul(mono(n), sub(sub(mono(2 * k2), P(1)), scal(k2, sub(mono(2), P(1)))))
        k1, kk2 = Fr(kvec[0]), Fr(kvec[1])
        c2 = -Q[6][6]
        # (7) bound minus one, as piecewise in r
        top = U0p - 1
        cut = (intercept - U0p) / slope
    else:
        kk = Fr(kvec)
    ps_ = p if not fourth else 2
    sc = mono(ps_)                      # scale r^p
    # ---------- pointwise (5) and zero-mode vectors
    zero_pieces = []
    for (lo, hi, sr) in pieces:
        s_pow = [None] + [mul(pw(sr, i), mono(ps_ - i)) for i in range(1, ps_ + 1)]    # s^i r^p
        if fourth:
            W0 = [mul(sub(mono(m), P(1)), sc), mul(sub(mono(n + 2), P(1)), sc), mul(sub(mono(n + 2 * k2), P(1)), sc), s_pow[1], s_pow[2], [], []]
            Js = [mul(Bf, sc), mul(Cf, sc), mul(Dk, sc), s_pow[1], s_pow[2]]
            U = [sub(Js[0], Js[1]), scal(-1, Js[1]), sub(Js[2], Js[1]), Js[3], Js[4], Js[0], Js[2]]
        else:
            W0 = [mul(sub(mono(m), P(1)), sc), mul(sub(mono(n + 2), P(1)), sc), []] + [s_pow[i] for i in range(1, p + 1)]
            Js = [mul(Bf, sc), mul(Cf, sc)] + [s_pow[i] for i in range(1, p + 1)]
            if off is None:
                Js[2] = add(Js[2], mul(T, sc))
            U = [sub(Js[0], Js[1]), scal(-1, Js[1]), Js[0]] + Js[2:]
        V = []
        for fi, Ji in zip(f, Js):
            V = add(V, scal(fi, Ji))
        vec = U + [V, Js[1]]
        if lo <= 1 <= hi:
            vec = [deflate1(q) if q else [] for q in vec]
        zero_pieces.append((lo, hi, vec))
        # E * r^{2p}
        Epoly = []
        for i in range(1, ps_ + 1):
            for j in range(1, ps_ + 1):
                q = i + j - 1
                term = sub(mul(pw(sr, q), mono(2 * ps_ - 1 - q)), scal(s0 ** q, mono(2 * ps_ - 1)))
                Epoly = add(Epoly, scal(R[i - 1][j - 1] * m * i * j / Fr(q), term))
        quad = quadform(Q, W0, W0)
        if fourth:
            Mbase = add(add(quad, Epoly), scal(-1, mul(add(scal(k1, Bf), scal(kk2, Dk)), mul(sc, sc))))
            Ls = []
            for ii in range(2):
                Li = []
                for jj in range(7):
                    if W0[jj]:
                        Li = add(Li, scal(Q[5 + ii][jj], W0[jj]))
                Li = add(Li, scal([k1, kk2][ii] / 2, sc))
                Ls.append(Li)
        else:
            Mbase = add(add(quad, Epoly), scal(-kk, mul(Bf, mul(sc, sc))))
            L3 = []
            for jj in range(len(W0)):
                if W0[jj]:
                    L3 = add(L3, scal(Q[2][jj], W0[jj]))
            L3 = add(L3, scal(kk / 2, sc))
        Pp = mul(sub(P(1), r), mono(ps_ - 1))        # (1/r - 1) r^p
        iso = iso_row(rec, l, a) if (fourth and n == 8) else [(l, H, [])]
        for A, (uA, w) in zip((a, b), uws):
            D = 1 - A
            M = add(Mbase, mul(add(scal(uA, T), scal(w, sub(Cf, P(D)))), mul(sc, sc)))
            M = sub(M, scal(D, mul(V, sc)))
            if not fourth:
                ok, info = max_parabola_negative(M, [(L3, Pp, Fr(1))], A, lo, hi, a, deflate_at_one=(A == 1))
                assert ok, ("pointwise", n, float(A), info)
            else:
                # split at the cut of the (7) bound and at the iso mesh
                for (u0, u1, phi) in [(lo, min(hi, cut), P(top)), (max(lo, cut), hi, sub(P(top), scal(slope, sub(r, P(cut)))))]:
                    if u0 >= u1:
                        continue
                    P2 = mul(phi, sc)
                    for (i0, i1, adj) in iso:
                        v0, v1 = max(u0, i0), min(u1, i1)
                        if v0 >= v1:
                            continue
                        Mi = add(M, mul(adj, mul(sc, sc)))
                        ok, info = max_parabola_negative(Mi, [(Ls[0], Pp, Fr(1)), (Ls[1], P2, c2)], A, v0, v1, a, deflate_at_one=(A == 1))
                        assert ok, ("pointwise4", n, float(A), info)
    # ---------- zero mode (4)
    dz = len(Q)
    Z = [[Fr(0)] * (dz + 2) for _ in range(dz + 2)]
    for i in range(dz):
        for j in range(dz):
            Z[i][j] = Q[i][j]
    Z[dz][dz + 1] = Z[dz + 1][dz] = Fr(-1, 2)
    splits, info = bivariate_ok(zero_pieces, Z)
    assert splits is not None, ("zero mode", info)
    out['zero_splits'] = splits
    if fourth:
        _, Y0p, U0p, slope, intercept = profile_two_lines(rec)
        plateau_general(n, k2, Y0p, U0p, slope, intercept)
    return out

def iso_row(rec, l, a):
    """Sec.7 row q(r) - int_r^inf d(t) q(t) dt, with verification of the rates (n=8)"""
    rate = [Fr(x) for x in rec['rate']]
    z = [Fr(x) for x in rec['z']]
    coeff = [Fr(0)] + [Fr(x) for x in rec['iso']] + [Fr(0)]
    N = len(rate)
    assert len(z) == N and len(coeff) == N + 1 and min(coeff) >= 0
    assert [Fr(x) for x in rec['mesh']] == [Fr(65, 100), Fr(89, 100)], "iso mesh"
    h = Fr(24, 100 * N)
    nodes = [Fr(65, 100) + i * h for i in range(N + 1)]
    assert l < nodes[0]
    base = 5 * iv.pi / 16
    def cap(v):  # normalized measure of cap of angle v on S^7 : int_0^v sin^6 / (5pi/16)
        return (5 * v / 16 - 15 * iv.sin(2 * v) / 64 + 3 * iv.sin(4 * v) / 64 - iv.sin(6 * v) / 192) / base
    for t, pz, d in zip(nodes[1:], z, rate):
        assert pz >= 1 and d >= 0
        if d == 0:
            continue
        cc = 16 / (10 * pz * pz - 8)
        g = lambda x: 1 - x ** 8 + cc * x ** 8 * (x * x - 1) / 2
        assert g(t) > g(pz)
        u = (1 - a - g(pz)) / (g(t) - g(pz))
        assert Fr(1, 2) <= u < 1
        # find v_low with cap(v_low) < 1-u certified  (so v_low < true angle of the cap of measure 1-u <= pi/2)
        lo_, hi_ = mpmath.mpf(0), mpmath.mpf('1.5707')
        target = iv.mpf(1 - u.numerator / mpmath.mpf(u.denominator)) if False else (iv.mpf(u.denominator - u.numerator) / u.denominator)
        for _ in range(70):
            mid = (lo_ + hi_) / 2
            if (cap(iv.mpf(mid)) - target).b < 0:
                lo_ = mid
            else:
                hi_ = mid
        Iu_over_u = iv.sin(iv.mpf(lo_)) ** 6 / base / (iv.mpf(u.numerator) / u.denominator)
        thetap = iv.mpf(l.numerator) / l.denominator / ((iv.mpf(t.numerator) / t.denominator) * iv.sqrt(iv.mpf(t.numerator) ** 2 / t.denominator ** 2 - iv.mpf(l.numerator) ** 2 / l.denominator ** 2))
        assert (Iu_over_u * thetap - iv.mpf(d.numerator) / d.denominator).a > 0, ("iso rate", float(t))
    # piecewise polynomial of the row
    r = P(0, 1)
    pieces = [(nodes[-1], Fr(2), [])]
    rest = Fr(0)
    for i in reversed(range(N)):
        y = scal(1 / h, sub(r, P(nodes[i])))
        qv = add(scal(coeff[i], sub(P(1), y)), scal(coeff[i + 1], y))
        # int_r^{node_{i+1}} d_i q(t) dt  with t = node_i + h*eta
        integ = scal(h * rate[i] / 2, add(scal(coeff[i], pw(sub(P(1), y), 2)), scal(coeff[i + 1], sub(P(1), mul(y, y)))))
        pieces.append((nodes[i], nodes[i + 1], sub(sub(qv, P(rest)), integ)))
        rest += h * rate[i] * (coeff[i] + coeff[i + 1]) / 2
    pieces.append((l, nodes[0], P(-rest)))
    return pieces

# ======================= Sec.7a ramp records (n>=9) and Sec.6 records for n>=9 =======================
def profile_two_lines(rec):
    """(k, Y0, U0, slope, intercept) of the stored profile Phi <= min(U0, intercept - slope r)."""
    pr = rec['profile']
    lines = [(Fr(c), Fr(s)) for c, s in pr['lines']]
    assert len(lines) == 2 and lines[0][1] == 0 and lines[1][1] > 0, "two-line profile"
    (U0, _), (c1, s1) = lines
    return int(pr['k']), Fr(pr['y']), U0, s1, c1 + s1

def bound7(rec):
    """returns (top-1, slope, cut, Y0, U0, intercept) of (7) : Phi <= min(U0, intercept - slope r)"""
    k, Y0, U0, S0, intercept = profile_two_lines(rec)
    cut = (intercept - U0) / S0
    return U0 - 1, S0, cut, Y0, U0, intercept

def plateau_general(n, k, Y0, top, slope, intercept):
    m = n - 1
    if n % 2 == 1:   # Y_n is rational for odd n: compare exactly (n = 7 uses Y0 = Y)
        q = (n - 1) // 2
        assert Y0 <= sum(Fr(comb(q, i) * (-1) ** i, 2 * i + 1) for i in range(q + 1)), "Y0 <= Y"
    else:
        assert (iv.mpf(Y0.numerator) / Y0.denominator - Y_interval(n)).b < 0
    def Ij(j):
        poly = []
        for i in range(m + 1):
            poly = add(poly, scal(Fr(comb(m, i) * (-1) ** i, j + i + 1), pw(P(1, -1), i)))
        return poly
    I0 = Ij(0)
    lo_, hi = Fr(0), Fr(1)
    assert ev(I0, 0) < Y0 < ev(I0, 1)
    for _ in range(40):
        mid = (lo_ + hi) / 2
        if ev(I0, mid) < Y0: lo_ = mid
        else: hi = mid
    d = sub(P(1), I0); pnum = sub(P(Y0), I0); tnum = P(1 - Y0)
    def N(j):
        res = scal(Fr(1, j + 1), pw(pnum, j + 1))
        for i in range(j + 1):
            res = add(res, scal(comb(j, i), mul(mul(pw(pnum, j - i), pw(tnum, 1 + i)), Ij(i))))
        return res
    N2 = N(2); N2k = N(2 * k)
    ck = Fr(1)
    for i in range(k):
        ck *= Fr(n + 2 + 2 * i, 1 + 2 * i)
    den = pw(scal(n + 2, N2), k)
    num = scal(ck * Y0 ** (k - 1), mul(N2k, pw(d, k - 1)))
    certify_sign(d, 0, hi, 1); certify_sign(N2, 0, hi, 1)
    certify_sign(sub(scal(top, den), num), 0, hi, 1)
    assert intercept > top
    gap = sub(scal(intercept, den), num)
    certify_sign(sub(mul(mul(gap, gap), scal(n + 2, N2)), scal(slope * slope * Y0, mul(pw(d, 3), mul(den, den)))), 0, hi, 1)
    return hi

def Kmult_k(n, k, j):
    r = Fr(1)
    for i in range(0, j // 2):
        r *= Fr(2 * k - 2 * i, n + 2 * k + 2 * i)
    return r

def spectral_general(n, Q, R, pfeat, k):
    """coords: 0:r^m-1, 1:r^{n+2}-1, 2:r^{n+2k}-1, 3..3+pfeat-1: features, then Ay1 (Funk of coord 0), Ay2 (K_k of coord 2)"""
    d = pfeat + 5
    assert len(Q) == d and Q[d - 2][d - 2] == -1 and Q[d - 1][d - 1] < 0 and Q[d - 2][d - 1] == 0
    def form(jl, rho, kap, deg2):
        Mx = [row[:] for row in Q]
        for i in range(pfeat):
            for kk in range(pfeat):
                Mx[3 + i][3 + kk] += lam(n, jl) * R[i][kk]
        free = [i for i in range(d - 2) if not (deg2 and i == 1)]
        Lm = []
        for i in range(d):
            row = []
            for fc in free:
                if i < d - 2:
                    row.append(Fr(1) if i == fc else Fr(0))
                elif i == d - 2:
                    row.append(rho if fc == 0 else Fr(0))
                else:
                    row.append(kap if fc == 2 else Fr(0))
            Lm.append(row)
        return matmul(transpose(Lm), matmul(Mx, Lm))
    jstar = max(8, 2 * k + 2)
    for j in range(2, 40, 2):
        assert ldl_pd(form(j, funk(n, j), Kmult_k(n, k, j), j == 2)), ("spectral", j)
    assert all(Kmult_k(n, k, j) == 0 for j in range(jstar, 100, 2))
    assert ldl_pd(form(jstar, funk(n, jstar), Fr(0), False)) and ldl_pd(form(jstar, funk(n, jstar + 2), Fr(0), False))

def check_generic(rec):
    """Sec.6 records (truncated s,s^2) and Sec.7a ramp records for n>=9, written from the text."""
    n = rec['n']; m = n - 1; k = profile_two_lines(rec)[0]
    l, H, a, b = [Fr(x) for x in rec['range']]
    ok, _ = radius_ok(n, l, H); assert ok
    Q, R = load(rec)
    top, slope, cut, Y0, U0, intercept = bound7(rec)
    e_hi = plateau_general(n, k, Y0, U0, slope, intercept)
    r = P(0, 1)
    T = scal(Fr(1, 2), sub(mono(n + 2), mono(n)))
    Bf = add(sub(mono(m), mono(n)), T)
    Cf = add(sub(P(1), mono(n)), scal(n, T))
    Dk = mul(mono(n), sub(sub(mono(2 * k), P(1)), scal(k, sub(mono(2), P(1)))))
    kv = [Fr(x) for x in rec['k']]
    f = [Fr(x) for x in rec['f']]
    uws = [[Fr(x) for x in uw] for uw in rec['uw']]
    assert uws[0][1] == uws[1][1]
    assert ldl_pd(R)
    spline = bool(rec.get('spline'))
    cells_ = []   # list of (lo, hi, feats (scaled by fac), fac_exp, Eextra(poly scaled by fac^2) )
    if 'ramps' in rec:
        rs = [Fr(x) for x in rec['ramps']]
        assert all(x > y for x, y in zip(rs, rs[1:])) and rs[0] < 1 and rs[-1] > l
        cs_ = [1 / x for x in rs]
        ds_ = [cs_[i + 1] - cs_[i] for i in range(len(rs) - 1)]
        nr = len(ds_)                         # number of ramps v_0..v_{nr-1}
        # cell index i in -1..nr : -1 : r in [rs[0], H] (all v=0); nr : r in [l, rs[-1]] (all v=1)
        def vr(i, j):   # v_j * r on cell i
            if j < i: return r[:]
            if j == i: return scal(1 / ds_[j], sub(P(1), scal(1 / rs[j], r)))
            return []
        def vprime(i, j):  # dv_j/dx on cell i (constant)
            return 1 / ds_[j] if j == i else Fr(0)
        if not spline:
            pf = nr; fac = 1
            heights = [Fr(x) for x in rec['height']]; loc = [Fr(x) for x in rec['loc']]
            assert len(heights) == nr + 1 and len(loc) == nr and min(heights) >= 0 and min(loc) >= 0
            for i in range(nr):
                assert loc[i] * ds_[i] ** 2 + (heights[i + 1] - heights[i]) * ds_[i] >= R[i][i], "gradient coefficient"
            for i in range(-1, nr + 1):
                lo = rs[i + 1] if i < nr else l
                hi = rs[i] if i >= 0 else H
                feats = [vr(i, j) for j in range(nr)]
                # E*r^2 = m r H(x) + b_i (r^2/l^2 - 1);  H(x) = h0 + sum_j (h_{j+1}-h_j) v_j(x)
                Hr = scal(heights[0], r)
                for j in range(nr):
                    Hr = add(Hr, scal(heights[j + 1] - heights[j], feats[j]))
                E = scal(m, Hr)
                if 0 <= i < nr:
                    E = add(E, scal(loc[i], sub(scal(1 / (l * l), mono(2)), P(1))))
                cells_.append((lo, hi, feats, E))
        else:
            pf = nr - 1; fac = 2
            for i in range(-1, nr + 1):
                lo = rs[i + 1] if i < nr else l
                hi = rs[i] if i >= 0 else H
                v1 = [vr(i, j) for j in range(nr)]           # v_j * r
                feats = []; wprime = []
                for j in range(pf):
                    dj, dj1 = ds_[j], ds_[j + 1]
                    # w_j r^2 = (d_j (v_j r)^2 + d_{j+1} (v_{j+1} r)(2r - v_{j+1} r)) / (d_j+d_{j+1})
                    wr2 = scal(1 / (dj + dj1), add(scal(dj, mul(v1[j], v1[j])), scal(dj1, mul(v1[j + 1], sub(scal(2, r), v1[j + 1])))))
                    feats.append(wr2)
                    wprime.append(scal(2 / (dj + dj1), sub(v1[j], v1[j + 1])))   # w_j' * r
                # E r^4 = (l^-2 - x^2) r^2 * (w' r)^T R (w' r) = (r^2/l^2 - 1) (w'r)^T R (w'r)
                quadw = []
                for a1 in range(pf):
                    for b1 in range(pf):
                        if R[a1][b1] and wprime[a1] and wprime[b1]:
                            quadw = add(quadw, scal(R[a1][b1], mul(wprime[a1], wprime[b1])))
                E = mul(sub(scal(1 / (l * l), mono(2)), P(1)), quadw)
                cells_.append((lo, hi, feats, E))
    else:
        # Sec.6 record with truncated s, s^2 (clearing factor r^2)
        assert rec.get('fourth')
        cpar = 1 + Fr(rec['offset']); pf = 2; fac = 2
        for (lo, hi, sr) in [(l, 1 / cpar, sub(P(1), scal(cpar, r))), (1 / cpar, H, [])]:
            feats = [mul(sr, r), mul(sr, sr)]           # s r^2, s^2 r^2
            Epoly = []
            for i in range(1, 3):
                for j in range(1, 3):
                    q = i + j - 1
                    Epoly = add(Epoly, scal(R[i - 1][j - 1] * m * i * j / Fr(q), mul(pw(sr, q), mono(3 - q))))
            cells_.append((lo, hi, feats, Epoly))
    spectral_general(n, Q, R, pf, k)
    d = pf + 5
    sc = mono(fac)
    zero_pieces = []
    for (lo, hi, feats, E) in cells_:
        W0 = [mul(sub(mono(m), P(1)), sc), mul(sub(mono(n + 2), P(1)), sc), mul(sub(mono(n + 2 * k), P(1)), sc)] + feats + [[], []]
        Js = [mul(Bf, sc), mul(Cf, sc), mul(Dk, sc)] + feats
        U = [sub(Js[0], Js[1]), scal(-1, Js[1]), sub(Js[2], Js[1])] + feats + [Js[0], Js[2]]
        V = []
        for fi, Ji in zip(f, Js):
            V = add(V, scal(fi, Ji))
        vec = U + [V, Js[1]]
        if lo <= 1 <= hi:
            vec = [deflate1(q) if q else [] for q in vec]
        zero_pieces.append((lo, hi, vec))
        quadp = quadform(Q, W0, W0)
        Mbase = add(add(quadp, E), scal(-1, mul(add(scal(kv[0], Bf), scal(kv[1], Dk)), mul(sc, sc))))
        Ls = []
        for ii in range(2):
            Li = []
            for jj in range(d):
                if W0[jj]:
                    Li = add(Li, scal(Q[d - 2 + ii][jj], W0[jj]))
            Ls.append(add(Li, scal(kv[ii] / 2, sc)))
        P1 = mul(sub(P(1), r), mono(fac - 1))
        c2 = -Q[d - 1][d - 1]
        for A, (uA, w) in zip((a, b), uws):
            D = 1 - A
            M = add(Mbase, mul(add(scal(uA, T), scal(w, sub(Cf, P(D)))), mul(sc, sc)))
            M = sub(M, scal(D, mul(V, sc)))
            for (u0, u1, phi) in [(lo, min(hi, cut), P(top)), (max(lo, cut), hi, sub(P(top), scal(slope, sub(r, P(cut)))))]:
                if u0 >= u1:
                    continue
                ok, info = max_parabola_negative(M, [(Ls[0], P1, Fr(1)), (Ls[1], mul(phi, sc), c2)], A, u0, u1, a, deflate_at_one=(A == 1))
                assert ok, ("pointwise", n, float(A), info)
    dz = d
    Z = [[Fr(0)] * (dz + 2) for _ in range(dz + 2)]
    for i in range(dz):
        for j in range(dz):
            Z[i][j] = Q[i][j]
    Z[dz][dz + 1] = Z[dz + 1][dz] = Fr(-1, 2)
    splits, info = bivariate_ok(zero_pieces, Z, maxsplit=8)
    assert splits is not None, "zero mode"
    return {'n': n, 'a': a, 'b': b, 'zero_splits': splits, 'e_hi': float(e_hi)}


# ============================================================================
# Records with n = 13 (second referee)
# ============================================================================

ctx.prec = 200


class Fail(Exception):
    pass


def need(c, msg):
    if not c:
        raise Fail(msg)


def Q_(s):
    if isinstance(s, int):
        return fmpq(s)
    if isinstance(s, str):
        f = Fraction(s)
        return fmpq(f.numerator, f.denominator)
    raise Fail(("bad number", s))


RX = fmpq_poly([0, 1])


class LP:
    """Laurent polynomial num(r)/r^s."""

    __slots__ = ("num", "s")

    def __init__(self, num, s=0):
        if not isinstance(num, fmpq_poly):
            num = fmpq_poly([num])
        self.num = num
        self.s = s

    @staticmethod
    def of(o):
        return o if isinstance(o, LP) else LP(fmpq_poly([o]) if not isinstance(o, fmpq_poly) else o)

    def __add__(self, o):
        o = LP.of(o)
        s = max(self.s, o.s)
        return LP(self.num * RX ** (s - self.s) + o.num * RX ** (s - o.s), s)

    __radd__ = __add__

    def __neg__(self):
        return LP(-self.num, self.s)

    def __sub__(self, o):
        return self + (-LP.of(o))

    def __rsub__(self, o):
        return LP.of(o) + (-self)

    def __mul__(self, o):
        o = LP.of(o)
        return LP(self.num * o.num, self.s + o.s)

    __rmul__ = __mul__

    def times_r(self, k):
        """multiply by r^k and return an honest polynomial"""
        need(self.s <= k, ("not polynomial after clearing", self.s, k))
        return self.num * RX ** (k - self.s)


r_ = LP(RX)
x_ = LP(fmpq_poly([1]), 1)
ONE = LP(fmpq_poly([1]))
ZERO = LP(fmpq_poly([]))


def rpow(j):
    return LP(RX ** j)


# ---------- exact sign tests by root isolation ----------

def to_int_poly_d5(p):
    den = p.denom()
    coeffs = [int(c * den) for c in p.coeffs()]
    return fmpz_poly(coeffs)


def positive_on_d5(p, lo, hi, tag):
    """p > 0 on the closed interval [lo,hi] (lo<hi rationals)"""
    if p.degree() < 0:
        raise Fail(("zero polynomial", tag))
    mid = (lo + hi) / 2
    need(p(mid) > 0, ("negative at midpoint", tag, float(lo), float(hi), float(p(mid))))
    if p.degree() == 0:
        return
    q = to_int_poly_d5(p)
    lo_a, hi_a = arb(lo), arb(hi)
    clean = True
    for c, mult in q.complex_roots():
        if not c.imag.is_zero():
            continue  # certified non-real
        re_ = c.real
        if re_ < lo_a or re_ > hi_a:
            continue  # certified outside [lo,hi]
        clean = False
        break
    if clean:
        return
    # fall back: exact Sturm count via sympy for a definitive answer
    import sympy
    X = sympy.Symbol("X")
    sp = sympy.Poly([sympy.Rational(int(c.p), int(c.q)) for c in reversed(p.coeffs())], X, domain="QQ")
    cnt = sp.count_roots(sympy.Rational(int(lo.p), int(lo.q)), sympy.Rational(int(hi.p), int(hi.q)))
    need(cnt == 0, ("root in interval", tag, float(lo), float(hi), cnt))
    STATS["sturm"] += 1


STATS = {"sturm": 0}


def divide_double_at_one(p, tag):
    d = fmpq_poly([1, -1]) ** 2  # (1-r)^2 = (r-1)^2
    q, rem = divmod(p, d)
    need(rem == 0, ("no exact double root at 1", tag))
    return q


# ---------- exact positive definiteness ----------

def is_pd(M, tag):
    n = len(M)
    A = [[M[i][j] for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            need(A[i][j] == A[j][i], ("not symmetric", tag))
    for k in range(n):
        piv = A[k][k]
        need(piv > 0, ("pivot not positive", tag, k, float(piv)))
        for i in range(k + 1, n):
            f = A[i][k] / piv
            if f == 0:
                continue
            for j in range(k + 1, n):
                A[i][j] -= f * A[k][j]
    return True


def matmul_d5(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum((A[i][k] * B[k][j] for k in range(m)), fmpq(0)) for j in range(p)] for i in range(n)]


def transpose_d5(A):
    return [list(row) for row in zip(*A)]


# ---------- scalar constants ----------

def Y_interval_d5(n):
    """Y = kappa_n/(2 kappa_{n-1}) as an Arb ball"""
    return arb.pi().sqrt() * arb(fmpq(n + 1, 2)).gamma() / (2 * arb(fmpq(n + 2, 2)).gamma())


def y_choice(n, rec):
    # the rational y < Y is now stored in the record (profile.y); check the conditions of the text
    Y = Y_interval_d5(n)
    y = Q_(rec["y"])
    need(arb(y) < Y and y > fmpq(1, n) and y < 1, "y choice")
    return y


def J_section1(n, Y):
    m = n - 1
    b = (n * Y - 1) / m
    return b ** 3 / 3 + (1 - b) * (b ** 2 / n + 2 * b * (1 - b) / (n * (n + 1)) + 2 * (1 - b) ** 2 / (n * (n + 1) * (n + 2)))


# ---------- profile lines: Phi <= min(c - s(r-1)) ----------

def I_poly(n, j):
    """I_j(e) = int_0^1 t^j (1-t+e t)^m dt = sum_i e^i C(m,i) B(j+i+1, m-i+1)  (beta integrals)"""
    m = n - 1
    out = []
    for i in range(m + 1):
        num = math.comb(m, i) * math.factorial(j + i) * math.factorial(m - i)
        den = math.factorial(m + j + 1)
        out.append(fmpq(num, den))
    return fmpq_poly(out)


def I_direct(n, j, e):
    """same integral by expanding (1-(1-e)t)^m in powers of t (independent cross-check)"""
    m = n - 1
    return sum((fmpq(math.comb(m, i)) * (-(1 - e)) ** i / (j + i + 1) for i in range(m + 1)), fmpq(0))


def ab(lo, hi):
    """arb ball containing [lo,hi] (rationals or arbs)"""
    return arb(lo).union(arb(hi))


def check_profile_d5(n, k, y, lines, tag):
    """For all e in [0,e*], I_0(e*)=y: c + s - s W(e) > c_k W^{2k} J_{2k}/y for each line (c,s)."""
    Ip = [I_poly(n, j) for j in range(2 * k + 1)]
    for j in range(2 * k + 1):
        for e in (fmpq(0), fmpq(1, 3), fmpq(7, 10), fmpq(1)):
            need(Ip[j](e) == I_direct(n, j, e), ("I_j formula", j, e))
    need(Ip[0](fmpq(0)) == fmpq(1, n), "I0(0)")
    lo, hi = fmpq(0), fmpq(1)
    need(Ip[0](hi) > y, "I0(1)>y")
    for _ in range(60):
        mid = (lo + hi) / 2
        if Ip[0](mid) < y:
            lo = mid
        else:
            hi = mid
    estar_hi = hi
    ck = fmpq(1)
    for i in range(k):
        ck *= fmpq(n + 2 + 2 * i, 1 + 2 * i)
    ya = arb(y)

    def bounds(e1, e2):
        I0lo, I0hi = Ip[0](e1), Ip[0](e2)
        if I0lo > y:
            return None, None  # whole subinterval beyond e*
        I0hi = min(I0hi, y)    # on [0,e*] I_0 <= y
        I = [ab(Ip[j](e1), Ip[j](e2)) for j in range(2 * k + 1)]
        # b = (y - I0)/(1 - I0) is decreasing in I0
        blo = (y - I0hi) / (1 - I0hi)
        bhi = (y - I0lo) / (1 - I0lo)
        b = ab(max(blo, fmpq(0)), bhi)

        def Jj(j):
            acc = arb(0)
            for i in range(j + 1):
                acc += math.comb(j, i) * b ** (j - i) * (1 - b) ** i * I[i]
            return b ** (j + 1) / (j + 1) + (1 - b) * acc

        J2 = Jj(2)
        J2k = Jj(2 * k)
        if not J2 > 0:
            return "split", None
        W = (ya / ((n + 2) * J2)).sqrt()
        Phi = arb(ck) * W ** (2 * k) * J2k / ya
        return W, Phi

    count = 0
    for (c, s) in lines:
        need(s >= 0, "negative slope")
        stack = [(fmpq(0), estar_hi)]
        while stack:
            e1, e2 = stack.pop()
            W, Phi = bounds(e1, e2)
            if W is None:
                continue
            if W != "split":
                marg = arb(c) + arb(s) - arb(s) * W - Phi
                if marg > 0:
                    count += 1
                    continue
            need(e2 - e1 > fmpq(1, 2 ** 44), ("profile line fails", tag, float(c), float(s), float(e1)))
            em = (e1 + e2) / 2
            stack += [(e1, em), (em, e2)]
    return count


# ---------- harmonic multipliers ----------

def funk_d5(n, j):
    q = fmpq(1)
    for i in range(2, j + 1, 2):
        q = -q * (i - 1) / (n + i - 3)
    return q


def lam_d5(n, j):
    return fmpq(j * (j + n - 2))


def mom(n, k, j):
    mm = fmpq(1)
    for i in range(2, j + 1, 2):
        mm = mm * (2 * k - i + 2) / (n + 2 * k + i - 2)
    return mm


# ---------- the record ----------

def check_record_d5(rec, tag="rec", verbose=False):
    n, k, top, diff = rec["n"], rec["k"], rec["top"], rec["diff"]
    need(isinstance(n, int) and n >= 13 and isinstance(k, int) and k >= 2 and isinstance(top, int) and top >= 0 and isinstance(diff, bool), "header")
    m = n - 1
    l, H, a, b, lo_ratio, hi_ratio = [Q_(v) for v in rec["ranges"]]
    has_hi = hi_ratio != 0
    need(0 < a < b <= 1, "volume interval")
    need(lo_ratio >= 0 and (not has_hi or hi_ratio > lo_ratio), "ratio interval")
    # §1 radius bounds
    need(l > 0 and l * l * (n + 2) <= 3, "lower radius bound l <= sqrt(3/(n+2))")
    Y = Y_interval_d5(n)
    Jb = J_section1(n, Y)
    need(arb(H) ** 2 > Y / ((n + 2) * Jb), "upper radius bound H >= sqrt(Y/((n+2)J))")
    need(l < 1 < H, "l<1<H")
    # §2 profile lines
    y = y_choice(n, rec)
    lines = [(Q_(c), Q_(s)) for c, s in rec["lines"]]
    nprof = check_profile_d5(n, k, y, lines, tag)
    # structure
    knots = [Q_(v) for v in rec["knots"]]
    need(all(knots[i] > knots[i + 1] for i in range(len(knots) - 1)), "knots decreasing")
    need(l < knots[-1] and knots[0] < H, "knots inside (l,H)")
    N = len(knots)
    cs = [1 / K for K in knots]
    ss = [cs[i + 1] - cs[i] for i in range(N - 1)]
    feats = []  # list of (index i, sign) ; sign -1 means 1 - w_i^0
    for i in range(N - 2):
        if top > 0 and i == top:
            continue
        feats.append((i, -1 if i < top else 1))
    nc = len(feats)
    need(top < nc or top == 0, "top")
    exps = [n - 1, n + 2, n + 2 * k] + ([n - 3] if diff else [])
    npow = len(exps)
    p = npow + nc
    o = 2 + (1 if diff else 0)
    d = p + o
    Qm = [[Q_(v) for v in row] for row in rec["Q"]]
    Zm = [[Q_(v) for v in row] for row in rec["Z"]]
    Rm = [[Q_(v) for v in row] for row in rec["R"]]
    t = [Q_(v) for v in rec["t"]]
    u = [Q_(v) for v in rec["u"]]
    g = Q_(rec["g"])
    bc = [Q_(v) for v in rec["bc"]]
    Vv = [Q_(v) for v in rec["V"]]
    vv = [Q_(v) for v in rec["vv"]]
    need(len(Qm) == d and all(len(row) == d for row in Qm), "Q shape")
    need(len(Zm) == p and len(Rm) == nc and len(bc) == nc and len(Vv) == p and len(t) == o and len(u) == 2 and len(vv) == 2, "shapes")
    # structural definitions from §5 of the text, now stored in the record: check them
    for i in range(p, d):
        for j in range(p, d):
            need(Qm[i][j] == 0, "Q_YY = 0")
    if not has_hi:
        need(vv[1] == 0, "no upper ratio row without an upper ratio bound")
    need(vv[0] >= 0 and vv[1] >= 0, "vv >= 0")
    # sign conditions on bc so that psi >= 0
    for (i, sg), c in zip(feats, bc):
        need((sg > 0 and c >= 0) or (sg < 0 and c <= 0), "bc sign")
    # --- piece data (functions of r on a piece), computed later; first the b==1 adjustment
    def spline_on_piece(rmid):
        xm = 1 / rmid
        vs, dvs = [], []
        for i in range(N - 1):
            if xm <= cs[i]:
                vs.append(ZERO); dvs.append(fmpq(0))
            elif xm >= cs[i + 1]:
                vs.append(ONE); dvs.append(fmpq(0))
            else:
                vs.append((x_ - cs[i]) * (1 / ss[i])); dvs.append(1 / ss[i])
        w, wp, wpp = [], [], []
        for (i, sg) in feats:
            den = ss[i] + ss[i + 1]
            w0 = (ss[i] * vs[i] * vs[i] + ss[i + 1] * vs[i + 1] * (2 - vs[i + 1])) * (1 / den)
            w0p = (vs[i] - vs[i + 1]) * (2 / den)
            w0pp = (dvs[i] - dvs[i + 1]) * 2 / den
            if sg < 0:
                w.append(1 - w0); wp.append(-w0p); wpp.append(-w0pp)
            else:
                w.append(w0); wp.append(w0p); wpp.append(w0pp)
        return w, wp, wpp

    if b == 1:
        # make L_i'(1)=0 for i>1 by choosing the coefficient of W_1=r^{n-1}-1 in L_i
        # derivative of spline features in r at r=1 from both sides: d/dr f(x) = -f'(x)/r^2
        derivs = []
        for side in (fmpq(1) - fmpq(1, 10 ** 9), fmpq(1) + fmpq(1, 10 ** 9)):
            w, wp, wpp = spline_on_piece(side)
            derivs.append([(-(wpi).times_r(8))(fmpq(1)) for wpi in wp])  # value of -w'(x) at r=1 (r^2 factor =1)
        need(derivs[0] == derivs[1], "spline derivative at 1 one-sided mismatch")
        dspl = derivs[0]
        for i in range(1, o):
            row = p + i
            rest = sum((Qm[row][j] * exps[j] for j in range(1, npow)), fmpq(0))
            rest += sum((Qm[row][npow + s] * dspl[s] for s in range(nc)), fmpq(0))
            need(Qm[row][0] == -rest / exps[0] and Qm[0][row] == Qm[row][0], "b = 1 convention for L_i'(1) = 0")
    # symmetry of Q
    for i in range(d):
        for j in range(d):
            need(Qm[i][j] == Qm[j][i], "Q symmetric")
    is_pd(Rm, "R")
    is_pd(Zm, "Z")
    # --- (2) degree zero
    # U: J -> mean of (W,Y)
    U = [[fmpq(0)] * p for _ in range(d)]
    for i in range(p):
        U[i][i] = fmpq(1)
    # power rows W_j: B_{e_j} - D for j=0,2,3 ; W_1 row = -D
    U[1][1] = fmpq(-1)
    U[0][1] = fmpq(-1)
    U[2][1] = fmpq(-1)
    if diff:
        U[3][1] = fmpq(-1)
    # Y rows
    ai = [0, 2] + ([3] if diff else [])
    eps = [1, 1] + ([-1] if diff else [])
    for i, (aj, ej) in enumerate(zip(ai, eps)):
        U[p + i][aj] = fmpq(ej)
    UtQU = matmul_d5(matmul_d5(transpose_d5(U), Qm), U)
    Hm = [row[:] for row in UtQU]
    for i in range(p):
        Hm[i][1] -= Vv[i] / 2
        Hm[1][i] -= Vv[i] / 2
    C0 = [[fmpq(1) if i == j else fmpq(0) for j in range(p)] for i in range(p)]
    if has_hi:
        C0[0][0], C0[0][1], C0[1][0], C0[1][1] = lo_ratio, hi_ratio, fmpq(1), fmpq(1)
    else:
        C0[0][0], C0[0][1], C0[1][0], C0[1][1] = fmpq(1), lo_ratio, fmpq(0), fmpq(1)
    G0 = matmul_d5(matmul_d5(transpose_d5(C0), Hm), C0)
    for i in range(p):
        for j in range(p):
            need(G0[i][j] - Zm[i][j] >= 0, ("degree zero N>=0", i, j, float(G0[i][j] - Zm[i][j])))
    # --- (3) positive degrees
    jstar = max(12, 2 * k + 2)
    # tail monotonicity claims (exact, for the range used)
    for j in range(jstar, jstar + 400, 2):
        r1 = lam_d5(n, j + 2) * abs(funk_d5(n, j + 2))
        r0 = lam_d5(n, j) * abs(funk_d5(n, j))
        need(r1 < r0, ("tail lambda|q| not decreasing", j))
    # symbolic: ratio = (j+2)(j+n)(j+1) / (j (j+n-2)(n+j-1)) < 1 for all j>=jstar:
    # denominator - numerator = (n-6) j^2 + (n^2-5n-4)... verify as polynomial in j with n fixed
    # ratio = (j+2)(j+n)(j+1) / (j (j+n-2)(n+j-1)) < 1 for all j >= jstar:
    # den - num as a polynomial in t = j - jstar must have positive coefficients
    tt = fmpq_poly([jstar, 1])
    num = (tt + 2) * (tt + n) * (tt + 1)
    den = tt * (tt + n - 2) * (tt + n - 1)
    dd = den - num
    need(all(cf > 0 for cf in dd.coeffs()), ("tail ratio", [str(c) for c in dd.coeffs()]))
    def degree_matrix(j, fq, flq, lamR, mj, drop_second):
        # vector v in R^p (W-coefficients); full vector Sv = (v, Y) with
        # Y_1 = fq v_0, Y_2 = mj v_2, Y_3 = -(fq + flq/(n-3)) v_3
        S = [[fmpq(0)] * p for _ in range(d)]
        for i in range(p):
            S[i][i] = fmpq(1)
        mult = [fq, mj] + ([-(fq + flq / (n - 3))] if diff else [])
        for i, aj in enumerate(ai):
            S[p + i][aj] = mult[i]
        M = matmul_d5(matmul_d5(transpose_d5(S), Qm), S)
        for i in range(nc):
            for jx in range(nc):
                M[npow + i][npow + jx] += lamR * Rm[i][jx]
            M[0][npow + i] -= flq * bc[i] / 2
            M[npow + i][0] -= flq * bc[i] / 2
        if drop_second:
            keep = [i for i in range(p) if i != 1]
            M = [[M[i][jx] for jx in keep] for i in keep]
        return M
    for j in range(2, jstar, 2):
        M = degree_matrix(j, funk_d5(n, j), lam_d5(n, j) * funk_d5(n, j), lam_d5(n, j), mom(n, k, j), j == 2)
        is_pd(M, ("degree", j))
    need(mom(n, k, jstar) == 0 and mom(n, k, jstar + 2) == 0, "m_j = 0 in tail")
    verts = [(fmpq(0), fmpq(0))]
    for j in (jstar, jstar + 2):
        qj = funk_d5(n, j)
        verts += [(fmpq(0), lam_d5(n, j) * qj), (qj, lam_d5(n, j) * qj)]
    for (fq, flq) in verts:
        M = degree_matrix(jstar, fq, flq, lam_d5(n, jstar), fmpq(0), False)
        is_pd(M, ("tail vertex", float(fq), float(flq)))
    # --- pointwise
    brk = set([l, H, fmpq(1)] + knots)
    for i in range(len(lines)):
        for j in range(i + 1, len(lines)):
            (c1, s1), (c2, s2) = lines[i], lines[j]
            if s1 != s2:
                rr = 1 + (c1 - c2) / (s1 - s2)
                if l < rr < H:
                    brk.add(rr)
    brk = sorted(brk)
    M_ = rpow(n)
    T_ = M_ * (rpow(2) - 1) * fmpq(1, 2)
    D_ = 1 - M_ + n * T_

    def Bj(j):
        return rpow(j) - M_ - (j - n) * T_

    B_ = Bj(n - 1)
    Cx = (1 / (l * l)) - x_ * x_
    npieces = 0
    for left, right in zip(brk, brk[1:]):
        npieces += 1
        mid = (left + right) / 2
        # active line
        vals = [c - s * (mid - 1) for c, s in lines]
        ia = min(range(len(lines)), key=lambda i: vals[i])
        ca, sa = lines[ia]
        for c, s in lines:
            for rr in (left, right):
                need(ca - sa * (rr - 1) <= c - s * (rr - 1), "active line not minimal on piece")
        w, wp, wpp = spline_on_piece(mid)
        Wv = [rpow(e) - 1 for e in exps] + w
        Jv = [B_, D_, Bj(n + 2 * k)] + ([Bj(n - 3)] if diff else []) + w
        psi = sum((c * f for c, f in zip(bc, wp)), ZERO)
        dpsi = sum((c * f for c, f in zip(bc, wpp)), fmpq(0))
        L = []
        for i in range(o):
            acc = LP.of(t[i])
            for j in range(p):
                if Qm[p + i][j] != 0:
                    acc = acc + 2 * Qm[p + i][j] * Wv[j]
            L.append(acc)
        P = [x_ - 1, LP.of(ca - sa * (r_ - 1) - 1)] + ([ONE] if diff else [])
        # (4)
        c4 = [L[0] - m * x_ * psi, L[0] - m * x_ * psi + dpsi * Cx] + L[1:]
        at1 = (left == 1 or right == 1)
        for z, f in enumerate(c4):
            pol = f.times_r(2)
            if b == 1 and at1 and z >= 2:
                pol = divide_double_at_one(pol, (tag, "L", z))
            positive_on_d5(pol, left, right, (tag, "cond4", z))
        # (5)
        WQW = ZERO
        for i in range(p):
            for j in range(p):
                if Qm[i][j] != 0:
                    WQW = WQW + Qm[i][j] * Wv[i] * Wv[j]
        tJ = sum((t[i] * eps[i] * Jv[ai[i]] for i in range(o)), ZERO)
        VJ = sum((Vv[i] * Jv[i] for i in range(p)), ZERO)
        ratio_terms = vv[0] * (B_ - lo_ratio * D_) + vv[1] * (hi_ratio * D_ - B_)
        LP_ = sum((L[i] * P[i] for i in range(o)), ZERO)
        wRw = ZERO
        for i in range(nc):
            for j in range(nc):
                if Rm[i][j] != 0:
                    wRw = wRw + Rm[i][j] * wp[i] * wp[j]
        ecoef = wRw - a * psi
        for uA, A in ((u[0], a), (u[1], b)):
            dA = 1 - A
            F0 = WQW - tJ + uA * T_ + g * (D_ - dA) - dA * VJ + ratio_terms + A * LP_
            for e_val, tagE in ((ZERO, "e=0"), (Cx, "e=C")):
                F = F0 + e_val * ecoef
                pol = -(F.times_r(4))
                if A == 1 and at1:
                    pol = divide_double_at_one(pol, (tag, "5", tagE))
                positive_on_d5(pol, left, right, (tag, "cond5", float(A), tagE))
    return dict(n=n, a=a, b=b, lo=lo_ratio, hi=hi_ratio if has_hi else None, pieces=npieces, profile_boxes=nprof)


def coverage_d5(results, n, start):
    """[start,1] x [0,inf) covered by the verified boxes?"""
    boxes = [(R["a"], R["b"], R["lo"], R["hi"]) for R in results if R["n"] == n]
    pts = sorted(set([start, fmpq(1)] + [x for bx in boxes for x in bx[:2] if start <= x <= 1]))
    for A0, A1 in zip(pts, pts[1:]):
        cover = sorted((lo, hi) for a, b, lo, hi in boxes if a <= A0 and b >= A1)
        z = fmpq(0)
        done = False
        for lo, hi in cover:
            if lo > z:
                break
            if hi is None:
                done = True
                break
            z = max(z, hi)
        if not done:
            return False, (float(A0), float(A1))
    return True, None



# ============================================================================
# Adapters to the unified format of certificates.json, coverage and main
# ============================================================================

def to_c4_format(rec):
    fam = rec["family"]
    r = {"n": rec["n"], "range": rec["range"], "Q": rec["Q"], "R": rec["R"], "f": rec["f"]}
    r["k"] = rec["t"][0] if fam == "poly" else rec["t"]
    r["uw"] = [[rec["u"][0], rec["g"]], [rec["u"][1], rec["g"]]]
    r["offset"] = rec.get("offset")
    if fam == "poly-moment":
        r["fourth"] = True
    if fam in ("ramp", "spline"):
        r["ramps"] = rec["knots"]
    if fam == "spline":
        r["spline"] = True
    if fam == "ramp":
        r["height"], r["loc"] = rec["height"], rec["loc"]
    if "iso" in rec:
        r["rate"], r["z"], r["iso"], r["mesh"] = rec["iso"]["rate"], rec["iso"]["z"], rec["iso"]["q"], rec["iso"]["mesh"]
    if "profile" in rec:
        r["profile"] = rec["profile"]
    return r


def to_d5_format(rec):
    lo, hi = rec["ratio"]
    pr = rec["profile"]
    return {"n": rec["n"], "k": int(pr["k"]), "top": rec["top"], "diff": rec["diff"],
            "ranges": list(rec["range"]) + [lo, hi if hi is not None else 0],
            "knots": rec["knots"], "lines": pr["lines"], "Q": rec["Q"], "Z": rec["Z"], "R": rec["R"],
            "t": rec["t"], "u": rec["u"], "g": rec["g"], "bc": rec["beta"], "V": rec["f"], "vv": rec["nu"],
            "y": pr["y"]}


def entropy_volume_iv(n, h0):
    return iv.exp(h0 * n) * iv.gamma(1 + iv.mpf(n) / 2) / (iv.pi * (n + 2)) ** (iv.mpf(n) / 2)


def main():
    args = sys.argv[1:]
    path = Path(args[0]) if args and args[0].endswith(".json") else Path(__file__).with_name("certificates.json")
    only = [int(a) for a in args if not a.endswith(".json")]
    data = json.loads(path.read_text())
    iv.dps = 60
    margins, count, h0 = entropy_check(data["entropy"])
    print("entropy lemma: (A.1) margins %.3g %.3g, (A.2) %d boxes, h_0 = %s > 1.2296" % (margins[0], margins[1], count, mpmath.nstr(mpmath.mpf(h0.a), 12)), flush=True)
    h0_used = iv.mpf(12296) / 10000
    assert (h0 - h0_used).a > 0, "h_0 > 1.2296"
    results = {}
    for rec in data["records"]:
        n = rec["n"]
        if only and n not in only:
            continue
        t0 = time.time()
        if rec["family"] == "spline-mixed":
            res = check_record_d5(to_d5_format(rec), tag=(n, str(rec["range"][2])))
            box = (Fr(str(res["a"])), Fr(str(res["b"])), Fr(str(res["lo"])), None if res["hi"] is None else Fr(str(res["hi"])))
        else:
            iv.dps = 50
            r = to_c4_format(rec)
            if rec["family"] in ("ramp", "spline") or (rec["family"] == "poly-moment" and n >= 9):
                res = check_generic(r)
            else:
                res = check_record(r)
            box = (res["a"], res["b"], Fr(0), None)
        results.setdefault(n, []).append((rec["family"], box, rec))
        print("  n=%d %s [%s, %s] ok (%.1fs)" % (n, rec["family"], rec["range"][2], rec["range"][3], time.time() - t0), flush=True)
    iv.dps = 60
    for n in sorted(results):
        boxes = [b for _, b, _ in results[n]]
        x = Fr(1)
        ends = sorted({b[0] for b in boxes} | {b[1] for b in boxes} | {x}, reverse=True)
        for y in ends[1:]:
            z, done = Fr(0), False
            for lo, hi in sorted((b[2], b[3]) for b in boxes if b[0] <= y and b[1] >= x):
                if lo > z:
                    break
                if hi is None:
                    done = True
                    break
                z = max(z, hi)
            if not done:
                break
            x = y
        if n <= 4:
            l, H = [Fr(v) for v in results[n][0][2]["range"][:2]]
            lower = chord_bound(n, l, H)
            assert lower >= x, ("coverage", n)
            how = "chord bound %.5f" % float(lower)
        else:
            vol = entropy_volume_iv(n, h0_used)
            assert (vol - iv.mpf(x.numerator) / x.denominator).a > 0, ("coverage", n)
            how = "entropy bound %.7f" % float(mpmath.mpf(vol.a))
        print("n=%2d: %d records, [%s, 1) excluded; %s > %.5f: passed" % (n, len(boxes), x, how, float(x)), flush=True)
    if not only:
        assert sorted(results) == list(range(3, 14)), "dimensions 3..13"
    print("ALL PASSED (independent checker)" if not only else "PASSED for n in %s (independent checker)" % only)


if __name__ == "__main__":
    main()
