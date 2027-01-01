#!/usr/bin/env python3
"""Exact verification of the certificates for the paper

    The sixth Busemann-Petty problem in dimensions up to thirteen
    (BIOS x Delirium Research Lab, 1 January 2027).

Usage:   python verify.py [certificates.json]

Only the standard library and python-flint are needed (tested with
python-flint 0.9.0).  Every number of a certificate is read as an exact
rational.  Signs of polynomials are proved with exact Bernstein coefficients
and bisection, positive definiteness with leading principal minors, and the
few transcendental quantities (pi, Gamma, log, exp, sin) are enclosed in Arb
balls.  A failed test raises VerificationError; no floating-point number and
no solver output is used anywhere.  Section and equation numbers refer to the
paper.  The checks for the families 'poly', 'poly-moment', 'ramp', 'spline'
follow the checker of note c4 and those for 'spline-mixed' the checker of
note d5; both were refereed.  This file merges them, reads all constants from
certificates.json, and adds the coverage test of Section 7.7.
"""

import json
import sys
from functools import lru_cache
from math import comb
from pathlib import Path

from flint import arb, ctx, fmpq, fmpq_mat, fmpq_poly, fmpz_mat

ctx.prec = 180
F = fmpq
Poly = fmpq_poly
Mat = fmpq_mat
X = Poly([0, 1])
ZERO = Poly([])


class VerificationError(Exception):
    pass


def check(cond, msg):
    if not cond:
        raise VerificationError(msg)


def rat(v):
    """Exact rational(s) from the strings of certificates.json."""
    if isinstance(v, list):
        return [rat(w) for w in v]
    check(isinstance(v, (str, int)) and not isinstance(v, bool), ("not a number", v))
    return F(str(v)) if isinstance(v, int) else F(v)


# --------------------------------------------------------------------------
# Section 7.1: exact polynomial tools
# --------------------------------------------------------------------------

def bernstein(g, lo, hi, deg=None):
    """Bernstein coefficients of degree deg of g on [lo, hi] (exact).

    With c_j the coefficients of g(lo + (hi - lo) s), the i-th coefficient is
    sum_{j <= i} binom(i, j) c_j / binom(deg, j); we obtain it as
    (1 + s)^deg c(s / (1 + s)) by reversal, translation and reversal."""
    d = g.degree() if deg is None else deg
    if d < 0:
        return [F(0)]
    check(g.degree() <= d, "Bernstein degree")
    c = g(lo + (hi - lo) * X)
    rev = Poly([c[d - i] for i in range(d + 1)])(1 + X)
    return [rev[d - i] / comb(d, i) for i in range(d + 1)]


def negative_on(g, lo, hi, tag, depth=0, limit=24):
    """Prove g < 0 on the closed interval [lo, hi] by bisection."""
    if max(bernstein(g, lo, hi)) < 0:
        return
    check(depth < limit and g((lo + hi) / 2) < 0 and g(lo) < 0 and g(hi) < 0,
          ("negativity fails", tag, float(lo), float(hi)))
    mid = (lo + hi) / 2
    negative_on(g, lo, mid, tag, depth + 1, limit)
    negative_on(g, mid, hi, tag, depth + 1, limit)


def positive_on(g, lo, hi, tag, limit=24):
    negative_on(-g, lo, hi, tag, 0, limit)


def deflate(g):
    """Exact division by (r - 1)^2; fails unless r = 1 is a double root."""
    q, rem = divmod(g, (X - 1) ** 2)
    check(rem == 0, "no double root at r = 1")
    return q


def pd(M, msg):
    """Symmetric and positive definite (all leading principal minors > 0)."""
    check(M == M.transpose(), (msg, "symmetry"))
    for i in range(1, M.nrows() + 1):
        check(Mat([[M[j, k] for k in range(i)] for j in range(i)]).det() > 0, (msg, "minor", i))


# --------------------------------------------------------------------------
# Sections 2-3: constants
# --------------------------------------------------------------------------

def Y_exact(n):
    """Y_n = kappa_n/(2 kappa_{n-1}) = int_0^1 (1-t^2)^{(n-1)/2} dt, exact for odd n."""
    if n % 2 == 0:
        return None
    q = (n - 1) // 2
    return sum((F(comb(q, i) * (-1) ** i, 2 * i + 1) for i in range(q + 1)), F(0))


def Y_ball(n):
    return arb.pi().sqrt() * arb(F(n + 1, 2)).gamma() / (2 * arb(F(n + 2, 2)).gamma())


def funk(n, j):
    """Multiplier q_j of the Funk transform (Lemma 2.1)."""
    q = F(1)
    for i in range(2, j + 1, 2):
        q *= F(-(i - 1), n + i - 3)
    return q


def moment_mult(n, k, j):
    """Multiplier m_j of the normalized kernel (u.v)^{2k} (Lemma 2.1)."""
    r = F(1)
    for i in range(2, j + 1, 2):
        r *= F(2 * k - i + 2, n + 2 * k + i - 2)
    return r


def lam(n, j):
    return j * (j + n - 2)


# --------------------------------------------------------------------------
# Appendix A: the two scalar inequalities of the entropy lemma
# --------------------------------------------------------------------------

def verify_entropy(E):
    c, d, D0, B, eta = (arb(rat(E[key])) for key in ("c", "d", "D0", "B", "eta"))
    nodes, vals = rat(E["nodes"]), rat(E["values"])
    L, U, h0 = rat(E["L"]), rat(E["U"]), rat(E["h0"])
    check(len(nodes) == len(vals) == 10 and nodes[0] == 0 and nodes[5] == 1, "weight table")
    check(all(p < q for p, q in zip(nodes, nodes[1:])), "weight nodes increase")
    check(0 < L <= nodes[1] and U >= nodes[8], "tail cut-offs inside the first and the last piece")
    # (A.1): maximum over a >= 1, v >= 0 is at (1, 3(t-1)) or (r0, 0)
    t = 1 / (6 * c)
    r0 = ((d * d + 8 * c).sqrt() - d) / (4 * c)
    check(t > 1 and r0 > t.sqrt(), "(A.1) branches")
    check(t.log() / 2 - 3 * c * (t - 1) < D0, "(A.1) at a = 1")
    check(r0.log() - c * (r0 * r0 - 1) - d * (r0 - 1) < D0, "(A.1) at a = r0")
    # pieces w = a + b x, F(x) = int_0^x w^2, H(x) = int_1^x w(s) ds/s
    pars = []
    Fv = F(0)
    for lo, hi, v, w in zip(nodes, nodes[1:], vals, vals[1:]):
        b = (w - v) / (hi - lo)
        a = v - lo * b
        check(a > 0 and b > 0, "weight segment with positive intercept and slope")

        def prim(x):
            return a * a * x + a * b * x * x + b * b * x ** 3 / 3

        k = Fv - prim(lo)
        Fv = prim(hi) + k
        pars.append((a, b, k))

    def base(i, x):
        a, b, _ = pars[i]
        return a * arb(x).log() + b * x

    g = [None] * 9  # H = g_i + a_i log x + b_i x on piece i, H(1) = 0, H continuous
    g[5] = -base(5, 1)
    for i in range(5, 8):
        g[i + 1] = g[i] + base(i, nodes[i + 1]) - base(i + 1, nodes[i + 1])
    for i in range(4, -1, -1):
        g[i] = g[i + 1] + base(i + 1, nodes[i + 1]) - base(i, nodes[i + 1])

    count = 0
    for i, (a, b, k) in enumerate(pars):
        aa, bb, kk = arb(a), arb(b), arb(k)
        lo = max(L, nodes[i])
        hi = nodes[i + 1] if i < 8 else U
        if i == 0:  # x J'(x) > 0 on (0, L]
            HL = g[0] + aa * arb(L).log() + bb * L
            check(-1 - (2 * HL + eta) * aa > 0, "(A.2) near 0")
        if i == 8:  # x J'(x) < 0 on [U, infinity)
            check(2 * g[8] + eta + 2 * aa * arb(U).log() > 0, "(A.2) tail, first")
            check(2 * c - 5 * bb * bb / 3 + (d + aa * bb) / U + abs(kk) / (2 * arb(U) ** 3) < 0,
                  "(A.2) tail, second")
        stack = [(lo, hi)]
        while stack:
            x0, x1 = stack.pop()
            x = arb((x0 + x1) / 2, (x1 - x0) / 2)
            z = x.log()
            H = g[i] + aa * z + bb * x
            G = aa * aa + aa * bb * x + bb * bb * x * x / 3 + kk / x
            J = c * (x * x - 1) + d * (x - 1) - z - H * H + G / 2 - eta * H
            if J < B:
                count += 1
            else:
                check(x1 - x0 > F(1, 2 ** 52), ("(A.2) inconclusive", float(x0)))
                mid = (x0 + x1) / 2
                stack.extend([(x0, mid), (mid, x1)])
    h0_true = (2 * arb.pi() * arb(1).exp()).log() / 2 - D0 - B
    check(h0_true > arb(h0), "h_0 = log(2 pi e)/2 - B - D_0 exceeds the stored constant")
    return count


def entropy_volume(n, h0):
    """Lower bound exp(h0 n) Gamma(1 + n/2) / (pi (n + 2))^{n/2} for A (Prop. 3.3)."""
    return (arb(h0) * n).exp() * arb(F(n + 2, 2)).gamma() / (arb.pi() * (n + 2)) ** F(n, 2)


# --------------------------------------------------------------------------
# Lemmas 3.1 and 3.2: radius bounds and the chord bound
# --------------------------------------------------------------------------

def radius_bounds(n, l, H):
    """Check l <= sqrt(3/(n+2)) and H >= sqrt(Y/((n+2)J)); return the chord bound."""
    Y = Y_exact(n)
    Y = arb(Y) if Y is not None else Y_ball(n)
    b0 = (n * Y - 1) / (n - 1)
    J = b0 ** 3 / 3 + (1 - b0) * (b0 * b0 / n + 2 * b0 * (1 - b0) / (n * (n + 1))
                                  + 2 * (1 - b0) ** 2 / (n * (n + 1) * (n + 2)))
    check(0 < l < 1 < H and (n + 2) * l * l <= 3, "lower radius bound")
    check(J > 0 and arb(H) ** 2 * (n + 2) * J > Y, "upper radius bound")
    return (H * H - l * l) / (l ** (-n) * (H * H - 1) + H ** (-n) * (1 - l * l))


# --------------------------------------------------------------------------
# Lemma 4.1: the moment majorant Phi_k <= min_(c,s) [c - s (r - 1)], condition (4.2)
# --------------------------------------------------------------------------

@lru_cache(None)
def check_profile(n, k, y, e_hi, lines):
    y, e_hi = F(y), F(e_hi)
    lines = [(F(c), F(s)) for c, s in lines]
    Ye = Y_exact(n)
    if Ye is not None:
        check(y <= Ye, "y <= Y")
    else:
        check(arb(y) < Y_ball(n), "y < Y")
    check(F(1, n) < y < 1, "1/n < y < 1")
    I = [Poly([F(comb(i + j, j), n * comb(n + j, j)) for i in range(n)]) for j in range(2 * k + 1)]
    check(I[0](F(0)) < y <= I[0](e_hi) and 0 < e_hi < 1, "bracket e_hi for I_0(e) = y")
    d0 = 1 - I[0]

    def N(j):  # d0^{j+1} J_j
        return (y - I[0]) ** (j + 1) / (j + 1) + sum(
            (comb(j, i) * (y - I[0]) ** (j - i) * (1 - y) ** (i + 1) * I[i] for i in range(j + 1)), ZERO)

    ck = F(1)
    for i in range(k):
        ck *= F(n + 2 + 2 * i, 1 + 2 * i)
    T0 = (n + 2) * N(2)
    positive_on(d0, F(0), e_hi, "profile d0")
    positive_on(T0, F(0), e_hi, "profile second moment")
    den = T0 ** k
    num = ck * y ** (k - 1) * N(2 * k) * d0 ** (k - 1)
    rhs = y * d0 ** 3 * T0 ** (2 * k - 1)
    for c, s in lines:
        check(s >= 0, "nonnegative slope")
        gap = (c + s) * den - num
        positive_on(gap, F(0), e_hi, ("profile line", float(c), float(s)))
        if s:
            positive_on(gap * gap - s * s * rhs, F(0), e_hi, ("profile line squared", float(c), float(s)))
    return True


def profile_of(rec):
    P = rec["profile"]
    k = P["k"]
    check(isinstance(k, int) and k >= 2, "moment order")
    lines = tuple((str(c), str(s)) for c, s in P["lines"])
    check_profile(rec["n"], k, str(P["y"]), str(P["e_hi"]), lines)
    return k, [(F(c), F(s)) for c, s in lines]


def profile_pieces(lines, lo, hi):
    """Split [lo, hi] where the active line of min_(c,s)(c - s(r-1)) changes.

    Returns (lo', hi', P(r) - 1) with the active line verified minimal at both
    ends of each piece (hence on the piece, all being affine)."""
    pts = {lo, hi}
    for c, s in lines:
        for e, z in lines:
            if s != z:
                v = 1 + (c - e) / (s - z)
                if lo < v < hi:
                    pts.add(v)
    pts = sorted(pts)
    out = []
    for left, right in zip(pts, pts[1:]):
        mid = (left + right) / 2
        c, s = min(lines, key=lambda L: L[0] - L[1] * (mid - 1))
        check(all(c - s * (r - 1) <= e - z * (r - 1) for e, z in lines for r in (left, right)),
              "active line")
        out.append((left, right, c - s * (X - 1) - 1))
    return out


# --------------------------------------------------------------------------
# Lemma 6.3: the isoperimetric row in dimension 8
# --------------------------------------------------------------------------

def cap_ratio(u):
    """Lower bound for I(u)/u on S^7, for 1/2 <= u < 1 (I = cap density)."""
    check(F(1, 2) <= u < 1, "cap target")
    base = 5 * arb.pi() / 16  # int_0^pi sin^6
    left, right = F(0), F(157, 100)
    for _ in range(58):
        mid = (left + right) / 2
        t = arb(mid)
        s, c = t.sin(), t.cos()
        integral = t
        for i in (2, 4, 6):
            integral = ((i - 1) * integral - c * s ** (i - 1)) / i
        if integral / base < arb(1 - u):
            left = mid
        else:
            right = mid
    return arb(left).sin() ** 6 / (base * u)


def iso_row(rec, l, h, a):
    """Pieces (lo, hi, poly) of the nonnegative-mean row q(r) - int_r^inf d q,
    covering [l, h] exactly."""
    iso = rec["iso"]
    check(rec["n"] == 8, "the isoperimetric row is written for n = 8")
    t0, t1 = rat(iso["mesh"])
    rate, z = rat(iso["rate"]), rat(iso["z"])
    coeff = [F(0)] + rat(iso["q"]) + [F(0)]
    N = len(rate)
    check(N > 0 and len(z) == N and len(coeff) == N + 1 and min(coeff) >= 0, "iso data")
    check(t0 < t1, "iso mesh increases")
    hw = (t1 - t0) / N
    nodes = [t0 + i * hw for i in range(N + 1)]
    check(l < nodes[0] and nodes[-1] < 1 < h, "iso mesh")
    for t, p, dd in zip(nodes[1:], z, rate):
        check(p >= 1 and dd >= 0, "iso coefficients")
        if not dd:
            continue
        slope = 16 / (10 * p * p - 8)

        def gfun(x):
            return 1 - x ** 8 + slope * x ** 8 * (x * x - 1) / 2

        check(gfun(t) > gfun(p), "Markov denominator")
        u = (1 - a - gfun(p)) / (gfun(t) - gfun(p))
        check(cap_ratio(u) * l / (t * arb(t * t - l * l).sqrt()) > arb(dd), "isoperimetric rate")
    ans = [(nodes[-1], h, ZERO)]
    rest = F(0)
    for i in reversed(range(N)):
        yv = (X - nodes[i]) / hw
        v = coeff[i] * (1 - yv) + coeff[i + 1] * yv
        integ = hw * rate[i] * ((1 - yv) ** 2 * coeff[i] + (1 - yv * yv) * coeff[i + 1]) / 2
        ans.append((nodes[i], nodes[i + 1], v - rest - integ))
        rest += hw * rate[i] * (coeff[i] + coeff[i + 1]) / 2
    return [(l, nodes[0], Poly([-rest]))] + ans


# --------------------------------------------------------------------------
# Section 7.5: sup over the outputs, pointwise tests (C3)
# --------------------------------------------------------------------------

def point_single(G, H, S, lo, hi, depth=0):
    """G < 0, and H < 0 wherever S >= 0 (one concave output, family 'poly')."""
    def neg(g):
        return max(bernstein(g, lo, hi)) < 0

    if neg(G) and (neg(H) or neg(S)):
        return
    check(depth < 24, ("pointwise", float(lo), float(hi)))
    mid = (lo + hi) / 2
    point_single(G, H, S, lo, mid, depth + 1)
    point_single(G, H, S, mid, hi, depth + 1)


def point_quad(g, S, A, lo, hi, depth=0):
    """a * sup_{y <= P} < 0 for several concave outputs (families with moments).

    g = a * (value at y = P); S = [(a c_i P_i - L_i, c_i)]; the vertex correction
    A S_i^2 / c_i is added unless S_i < 0 on the whole subinterval."""
    bound = g
    for s, c in S:
        if max(bernstein(s, lo, hi)) >= 0:
            bound += A * s ** 2 / c
    if A == 1 and lo <= 1 <= hi and bound(1) == 0 and bound.derivative()(1) == 0:
        bound = deflate(bound)
    if max(bernstein(bound, lo, hi)) < 0:
        return
    check(depth < 24, ("moment pointwise", float(lo), float(hi)))
    mid = (lo + hi) / 2
    point_quad(g, S, A, lo, mid, depth + 1)
    point_quad(g, S, A, mid, hi, depth + 1)


def radial_basics(n):
    T = X ** n * (X * X - 1) / 2
    B = X ** (n - 1) - X ** n + T
    C = 1 - X ** n + n * T
    return T, B, C


def Bk(n, k):
    """B_{n+2k} = r^n (r^{2k} - 1 - k (r^2 - 1))."""
    return X ** n * (X ** (2 * k) - 1 - k * (X * X - 1))


# --------------------------------------------------------------------------
# Family 'poly' = P (Section 6.1, one output z)
# --------------------------------------------------------------------------

def spectral_poly(n, Q, R):
    pd(R, "R")
    d = Q.nrows()
    check(Q == Q.transpose() and Q[2, 2] == -1, "Q_yy = -1")
    cases = [(2, funk(n, 2)), (4, funk(n, 4)), (6, funk(n, 6)), (8, funk(n, 8)), (8, funk(n, 10))]
    for j, z in cases:
        cols = [k for k in range(d) if k != 2 and (j != 2 or k != 1)]
        L = Mat([[z if (i == 2 and k == 0) else int(i == k) for k in cols] for i in range(d)])
        M = Mat(Q)
        for i in range(d - 3):
            for k in range(d - 3):
                M[i + 3, k + 3] += lam(n, j) * R[i, k]
        pd(L.transpose() * M * L, ("spectral", j))


def check_poly(rec):
    n = rec["n"]
    m = n - 1
    l, h, a, b = rat(rec["range"])
    check(0 < a < b <= 1, "volume interval")
    chord = radius_bounds(n, l, h)
    Q, R = Mat(rat(rec["Q"])), Mat(rat(rec["R"]))
    p = R.nrows()
    d = 3 + p
    check(Q.nrows() == Q.ncols() == d and R.ncols() == p and p == 2, "shapes: features (s, s^2)")
    spectral_poly(n, Q, R)
    t = rat(rec["t"])
    check(len(t) == 1, "one output multiplier")
    k = t[0]
    ua, ub = rat(rec["u"])
    g = rat(rec["g"])
    f = rat(rec["f"])
    check(len(f) == p + 2, "length of f")
    if rec["offset"] is None:
        lower = 1 / h - 1
        pieces = [(l, h, 1 - X)]
    else:
        c = 1 + rat(rec["offset"])
        check(1 < c < 1 / l, "cutoff")
        lower = F(0)
        pieces = [(l, 1 / c, 1 - c * X), (1 / c, h, ZERO)]
    T, B, C = radial_basics(n)
    modes = []
    for left, right, Yp in pieces:
        D = X ** p  # clearing factor r^p; Yp = s * r
        W = [(X ** m - 1) * D, (X ** (n + 2) - 1) * D, ZERO] + [Yp ** i * X ** (p - i) for i in range(1, p + 1)]
        J = [B * D, C * D] + W[3:]
        if rec["offset"] is None:
            J[2] += T * D  # s + T, so that every entry has a double zero at r = 1
        U = [J[0] - J[1], -J[1], J[0]] + J[2:]
        V = sum((ci * ji for ci, ji in zip(f, J)), ZERO)
        vec = U + [V, J[1]]
        if left <= 1 <= right:
            vec = [deflate(q) for q in vec]
        modes.append((left, right, vec))
        M = sum((Q[i, j] * W[i] * W[j] for i in range(d) for j in range(d)), ZERO) - k * B * D ** 2
        for i in range(1, p + 1):
            for j in range(1, p + 1):
                e = i + j - 1
                M += R[i - 1, j - 1] * m * i * j / e * (Yp ** e * X ** (2 * p - 1 - e) - lower ** e * X ** (2 * p - 1))
        L = sum((Q[2, i] * W[i] for i in range(d)), ZERO) + k * D / 2
        P = (1 - X) * X ** (p - 1)
        for A, u in ((a, ua), (b, ub)):
            M0 = M + (u * T + g * (C - (1 - A))) * D ** 2 - (1 - A) * V * D
            G = M0 + A * (2 * L * P - a * P ** 2)
            S = a * P - L
            H = a * G + A * S ** 2
            if A == 1 and left <= 1 <= right:
                G = deflate(G)
            point_single(G, H, S, left, right)
    # degree zero (Lemma 5.2): U(r)^T Q U(t) >= (C(r) V(t) + C(t) V(r))/2
    Z = Mat(d + 2, d + 2)
    for i in range(d):
        for j in range(d):
            Z[i, j] = Q[i, j]
    Z[d, d + 1] = Z[d + 1, d] = F(-1, 2)
    for splits in (1, 2, 4, 8, 16, 32):
        rows = []
        for left, right, vec in modes:
            deg = max(q.degree() for q in vec)
            for i in range(splits):
                s0 = left + (right - left) * i / splits
                s1 = s0 + (right - left) / splits
                rows += list(zip(*(bernstein(q, s0, s1, deg) for q in vec)))
        L0 = Mat([list(z) for z in rows])
        if all(v >= 0 for v in (L0 * Z * L0.transpose()).entries()):
            break
    else:
        raise VerificationError("degree zero")
    return {"n": n, "a": a, "b": b, "ratio": (F(0), None), "chord": chord, "l": l, "H": h}


# --------------------------------------------------------------------------
# Family 'poly-moment' = P-Phi (Section 6.1 with the output Phi_k, and Lemma 6.3)
# --------------------------------------------------------------------------

def moment_pieces(n, k, l, h, o):
    T, B, C = radial_basics(n)
    D = Bk(n, k)
    for left, right, Yp in [(l, 1 / (1 + o), 1 - (1 + o) * X), (1 / (1 + o), h, ZERO)]:
        yield left, right, [B * X ** 2, C * X ** 2, D * X ** 2, Yp * X, Yp ** 2]


def normalized_controls(pieces, splits):
    """Bernstein control rows, each divided by its (positive) C-coordinate."""
    for left, right, js in pieces:
        if left <= 1 <= right:
            js = [deflate(q) for q in js]
        deg = max(q.degree() for q in js)
        for i in range(splits):
            lo = left + (right - left) * i / splits
            hi = left + (right - left) * (i + 1) / splits
            for row in zip(*(bernstein(q, lo, hi, deg) for q in js)):
                check(row[1] > 0, "positive C control coefficient")
                yield [z / row[1] for z in row]


def spectral_two_outputs(n, k, Q, R, nfeat, tail):
    """Degrees 2, ..., tail + 2 with lambda_min(degree, tail); coordinates:
    (pi_{n-1}, pi_{n+2}, pi_{n+2k}, features, y_z, y_Phi)."""
    d = nfeat + 5
    for degree in range(2, tail + 3, 2):
        z = funk(n, degree)
        j = min(degree, tail)
        M = Mat(Q)
        for i in range(nfeat):
            for t in range(nfeat):
                M[i + 3, t + 3] += lam(n, j) * R[i, t]
        L = Mat(d, d - 2)
        for i in range(d - 2):
            L[i, i] = 1
        L[d - 2, 0] = z
        L[d - 1, 2] = moment_mult(n, k, j)
        if j == 2:
            L = Mat([[L[i, t] for t in range(d - 2) if t != 1] for i in range(d)])
        pd(L.transpose() * M * L, ("spectral", degree))


def check_poly_moment(rec):
    n = rec["n"]
    m = n - 1
    l, h, a, b = rat(rec["range"])
    o = rat(rec["offset"])
    check(0 < a < b <= 1 and 0 < l < 1 / (1 + o) < 1 < h, "parameters")
    chord = radius_bounds(n, l, h)
    k, lines = profile_of(rec)
    Q, R = Mat(rat(rec["Q"])), Mat(rat(rec["R"]))
    t = rat(rec["t"])
    f = rat(rec["f"])
    ua, ub = rat(rec["u"])
    g = rat(rec["g"])
    check(Q.nrows() == Q.ncols() == 7 and Q == Q.transpose() and R.nrows() == R.ncols() == 2, "shapes")
    check(len(t) == 2 and len(f) == 5, "lengths")
    check(Q[5, 5] == -1 and Q[6, 6] < 0 and Q[5, 6] == 0, "Q_yy = -diag(1, c)")
    weights = [F(1), -Q[6, 6]]
    pd(R, "R")
    tail = max(8, 2 * k + 2)
    spectral_two_outputs(n, k, Q, R, 2, tail)
    # degree zero (Lemma 5.2) with normalized control rows
    U, v = [], []
    for row in normalized_controls(list(moment_pieces(n, k, l, h, o)), 3):
        z, c, dd, s1, s2 = row
        U.append([z - c, -c, dd - c, s1, s2, z, dd])
        v.append(sum(fi * ri for fi, ri in zip(f, row)))
    MU = Mat(U) * Q * Mat(U).transpose()
    check(all(2 * MU[i, j] >= vi + vj for i, vi in enumerate(v) for j, vj in enumerate(v)), "degree zero")
    # pointwise
    iso = iso_row(rec, l, h, a) if "iso" in rec else [(l, h, ZERO)]
    T, B, C = radial_basics(n)
    for left, right, J in moment_pieces(n, k, l, h, o):
        Yp = J[3] // X
        check(X * Yp == J[3], "piece")
        W = [(X ** e - 1) * X ** 2 for e in (m, n + 2, n + 2 * k)] + J[3:]
        M = sum((Q[i, j] * W[i] * W[j] for i in range(5) for j in range(5)), ZERO) - (t[0] * J[0] + t[1] * J[2]) * X ** 2
        for i in (1, 2):
            for j in (1, 2):
                e = i + j - 1
                M += R[i - 1, j - 1] * m * i * j / e * Yp ** e * X ** (3 - e)
        V = sum((fi * ji for fi, ji in zip(f, J)), ZERO)
        L = [sum((Q[i + 5, j] * W[j] for j in range(5)), ZERO) + t[i] * X ** 2 / 2 for i in range(2)]
        for A, u in ((a, ua), (b, ub)):
            M0 = M + u * T * X ** 4 + (g * (J[1] - (1 - A) * X ** 2) - (1 - A) * V) * X ** 2
            for lo, up, phi in profile_pieces(lines, left, right):
                P = [(1 - X) * X, phi * X ** 2]
                G = M0 + A * sum((pp * (2 * zz - a * cc * pp) for pp, zz, cc in zip(P, L, weights)), ZERO)
                for ll, rr, adj in iso:
                    if max(lo, ll) >= min(rr, up):
                        continue
                    point_quad(a * (G + adj * X ** 4),
                               [(a * cc * pp - zz, cc) for pp, zz, cc in zip(P, L, weights)],
                               A, max(lo, ll), min(rr, up))
    return {"n": n, "a": a, "b": b, "ratio": (F(0), None), "chord": chord, "l": l, "H": h}


# --------------------------------------------------------------------------
# Families 'ramp' = L and 'spline' = S (Sections 6.2 and 6.3, outputs z and Phi_k)
# --------------------------------------------------------------------------

def ramp_cells(n, k, l, h, rs, spline):
    T, B, C = radial_basics(n)
    D = Bk(n, k)
    sizes = [1 / t - 1 / s for s, t in zip(rs, rs[1:])]
    if spline:
        p = len(sizes) - 1
        for i in range(-1, p + 2):
            left = rs[i + 1] if i <= p else l
            right = rs[i] if i >= 0 else h
            clip = [X if j < i else (1 - X / rs[j]) / sizes[j] if j == i else ZERO for j in range(p + 1)]
            V, Md = [], []
            for j in range(p):
                sa, sb = sizes[j:j + 2]
                u, v = clip[j:j + 2]
                V.append((sa * u ** 2 + sb * v * (2 * X - v)) / (sa + sb))  # w_j r^2
                Md.append(2 * (u - v) / (sa + sb))  # w_j' r
            yield left, right, Md, [X ** 2 * B, X ** 2 * C, X ** 2 * D] + V
        return
    p = len(sizes)
    for i in range(-1, p + 1):
        left = rs[i + 1] if i < p else l
        right = rs[i] if i >= 0 else h
        V = [X if j < i else (1 - X / rs[j]) / sizes[j] if j == i else ZERO for j in range(p)]  # v_j r
        yield left, right, i, [X * B, X * C, X * D] + V


def check_ramp(rec):
    n = rec["n"]
    spline = rec["family"] == "spline"
    l, h, a, b = rat(rec["range"])
    rs = rat(rec["knots"])
    p = len(rs) - 1 - int(spline)
    factor = X ** (1 + int(spline))
    d = p + 5
    check(0 < a < b < 1 and p > 0 and 1 > rs[0] and rs[-1] > l, "ramp range")
    check(all(x > y for x, y in zip(rs, rs[1:])), "knots decreasing")
    chord = radius_bounds(n, l, h)
    k, lines = profile_of(rec)
    Q, R = Mat(rat(rec["Q"])), Mat(rat(rec["R"]))
    check(Q == Q.transpose() and Q.nrows() == d and R.nrows() == p, "shapes")
    check(Q[d - 2, d - 2] == -1 and Q[d - 1, d - 1] < 0 and Q[d - 2, d - 1] == 0, "Q_yy = -diag(1, c)")
    wt = [F(1), -Q[d - 1, d - 1]]
    t = rat(rec["t"])
    f = rat(rec["f"])
    ua, ub = rat(rec["u"])
    g = rat(rec["g"])
    check(len(t) == 2 and len(f) == p + 3, "lengths")
    pd(R, "R")
    if not spline:
        heights, loc = rat(rec["height"]), rat(rec["loc"])
        check(len(heights) == p + 1 and len(loc) == p and min(heights) >= 0 and min(loc) >= 0,
              "nonnegative heights and local multipliers")
        for i in range(p):
            delta = 1 / rs[i + 1] - 1 / rs[i]
            check(delta > 0 and loc[i] * delta ** 2 + (heights[i + 1] - heights[i]) * delta >= R[i, i],
                  "ramp energy (6.1)")
    spectral_two_outputs(n, k, Q, R, p, max(8, 2 * k + 2))
    # degree zero (Lemma 5.2), integer arithmetic after clearing each row separately
    U, fv = [], []
    cells = list(ramp_cells(n, k, l, h, rs, spline))
    for row in normalized_controls([(lo, hi, js) for lo, hi, _, js in cells], 1):
        z, c, gg = row[:3]
        U.append([z - c, -c, gg - c] + row[3:] + [z, gg])
        fv.append(sum(fi * ri for fi, ri in zip(f, row)))
    rows = []
    for vector, value in zip(U, fv):
        row, den = Mat([vector + [value, F(1)]]).numer_denom()
        check(den > 0, "row denominator")
        rows.append(row.entries())
    rows = fmpz_mat(rows)
    Zm = Mat(d + 2, d + 2)
    for i in range(d):
        for j in range(d):
            Zm[i, j] = 2 * Q[i, j]
    Zm[d, d + 1] = Zm[d + 1, d] = -1
    Zm, den = Zm.numer_denom()
    check(den > 0, "matrix denominator")
    check(all(v >= 0 for v in (rows * Zm * rows.transpose()).entries()), "degree zero")
    # pointwise
    T, B, C = radial_basics(n)
    for left, right, index, J in cells:
        W = [(X ** e - 1) * factor for e in (n - 1, n + 2, n + 2 * k)] + J[3:]
        if spline:
            E = (X ** 2 / l ** 2 - 1) * sum((R[i, j] * index[i] * index[j] for i in range(p) for j in range(p)), ZERO)
        else:
            E = (n - 1) * (heights[0] * X + sum(((heights[i + 1] - heights[i]) * J[i + 3] for i in range(p)), ZERO))
            if 0 <= index < p:
                E += loc[index] * (X ** 2 / l ** 2 - 1)
        M = (sum((Q[i, j] * W[i] * W[j] for i in range(d - 2) for j in range(d - 2)), ZERO) + E
             - (t[0] * J[0] + t[1] * J[2]) * factor)
        V = sum((fi * ji for fi, ji in zip(f, J)), ZERO)
        L = [sum((Q[d - 2 + i, j] * W[j] for j in range(d - 2)), ZERO) + t[i] * factor / 2 for i in range(2)]
        for A, u in ((a, ua), (b, ub)):
            M0 = M + u * T * factor ** 2 + (g * (J[1] - (1 - A) * factor) - (1 - A) * V) * factor
            for lo, up, phi in profile_pieces(lines, left, right):
                P = [(1 - X) * X ** int(spline), phi * factor]
                G = M0 + A * sum((y * (2 * z - a * c * y) for y, z, c in zip(P, L, wt)), ZERO)
                point_quad(a * G, [(a * c * y - z, c) for y, z, c in zip(P, L, wt)], A, lo, up)
    return {"n": n, "a": a, "b": b, "ratio": (F(0), None), "chord": chord, "l": l, "H": h}


# --------------------------------------------------------------------------
# Family 'spline-mixed' = SM (Section 6.3, Lemmas 4.2 and 5.3: section derivative, mixed test, cone)
# --------------------------------------------------------------------------

def spline_features(knots, top, r):
    """On the cell containing 1/r: (w r^2, w' r, w''), with the first `top`
    features replaced by 1 - w and index `top` omitted."""
    c = [1 / t for t in knots]
    ds = [b - a for a, b in zip(c, c[1:])]
    v, vp = [], []
    for a, b in zip(c, c[1:]):
        v.append(ZERO if 1 / r < a else X if 1 / r > b else (1 - a * X) / (b - a))
        vp.append(1 / (b - a) if a < 1 / r < b else F(0))
    w, wp, wpp = [], [], []
    for i, (a, b) in enumerate(zip(ds, ds[1:])):
        if top and i == top:
            continue
        sign = -1 if i < top else 1
        w.append((X ** 2 if sign < 0 else ZERO) + sign * (a * v[i] ** 2 + b * v[i + 1] * (2 * X - v[i + 1])) / (a + b))
        wp.append(sign * 2 * (v[i] - v[i + 1]) / (a + b))
        wpp.append(sign * 2 * (vp[i] - vp[i + 1]) / (a + b))
    return w, wp, wpp


def dot(v, w):
    check(len(v) == len(w), "length")
    return sum((x * y for x, y in zip(v, w)), ZERO)


def form(v, A):
    return sum((v[i] * dot(v, row) for i, row in enumerate(A.tolist())), ZERO)


def check_spline_mixed(rec):
    n, top, diff = rec["n"], rec["top"], rec["diff"]
    check(isinstance(n, int) and n >= 13 and isinstance(top, int) and top >= 0 and isinstance(diff, bool), "indices")
    l, h, a, b = rat(rec["range"])
    lo_r = rat(rec["ratio"][0])
    hi_r = None if rec["ratio"][1] is None else rat(rec["ratio"][1])
    check(0 < a < b <= 1 and lo_r >= 0 and (hi_r is None or hi_r > lo_r), "parameters")
    chord = radius_bounds(n, l, h)
    k, lines = profile_of(rec)
    knots = rat(rec["knots"])
    check(l < knots[-1] and knots[0] < h and all(x > y for x, y in zip(knots, knots[1:])), "knots")
    o = 2 + int(diff)
    nc = len(knots) - 2 - int(top > 0)
    check(0 <= top < nc, "spline counts")
    p = nc + o + 1
    d = p + o
    powers = [n - 1, n + 2, n + 2 * k] + ([n - 3] if diff else [])
    ai = [0, 2] + ([3] if diff else [])
    sign = [1, 1] + ([-1] if diff else [])
    Q, Z, R = (Mat(rat(rec[key])) for key in ("Q", "Z", "R"))
    t, u, f, beta, nu = (rat(rec[key]) for key in ("t", "u", "f", "beta", "nu"))
    g = rat(rec["g"])
    check(len(t) == o and len(u) == len(nu) == 2 and len(f) == p and len(beta) == nc and min(nu) >= 0, "coefficients")
    check(Q.ncols() == d and Q == Q.transpose() and R.nrows() == nc and Z.nrows() == p, "shape")
    check(all(Q[i, j] == 0 for i in range(p, d) for j in range(p, d)), "Q_YY = 0")
    check(hi_r is not None or nu[1] == 0, "no upper ratio row without an upper ratio bound")
    check(all(x <= 0 for x in beta[:top]) and all(x >= 0 for x in beta[top:]), "psi >= 0")
    pd(R, "R")
    pd(Z, "Z")
    # degree zero (Lemma 5.3)
    U = Mat(d, p)
    C0 = Mat(p, p)
    for i in range(p):
        C0[i, i] = U[i, i] = 1
    for i, j in enumerate(ai):
        U[j, 1] = -1
        U[p + i, j] = sign[i]
    U[1, 1] = -1
    H = U.transpose() * Q * U
    for i in range(p):
        H[i, 1] -= f[i] / 2
        H[1, i] -= f[i] / 2
    if hi_r is not None:
        C0[0, 0], C0[0, 1], C0[1, 0] = lo_r, hi_r, 1
    else:
        C0[0, 1] = lo_r
    check(min((C0.transpose() * H * C0 - Z).entries()) >= 0, "degree zero")
    # positive degrees (C1) with the tail lemma (Lemma 7.1(b))
    last = max(12, 2 * k + 2)
    tt = Poly([last, 1])  # j = last + tt
    num = (tt + 2) * (tt + n) * (tt + 1)
    den = tt * (tt + n - 2) * (tt + n - 1)
    check(all(cf > 0 for cf in (den - num).coeffs()), "lambda_j |q_j| decreasing for j >= j_*")
    rr = mm = F(1)
    for j in range(2, last + 3, 2):
        rr = funk(n, j)
        mm = moment_mult(n, k, j)
        q = min(j, last)
        tr = lam(n, j) * rr
        opts = [(rr, tr)]
        if j >= last:
            check(mm == 0, "m_j = 0 in the tail")
            opts.append((F(0), tr))
            if j == last:
                opts.append((F(0), F(0)))
        for fq, ff in opts:
            mult = [fq, mm] + ([-fq - ff / (n - 3)] if diff else [])
            S = Mat(d, p)
            for i in range(p):
                S[i, i] = 1
            for i, z in enumerate(ai):
                S[p + i, z] = mult[i]
            Hj = S.transpose() * Q * S
            for i in range(nc):
                for v in range(nc):
                    Hj[p - nc + i, p - nc + v] += lam(n, q) * R[i, v]
                Hj[0, p - nc + i] -= ff * beta[i] / 2
                Hj[p - nc + i, 0] -= ff * beta[i] / 2
            if j == 2:
                Hj = Mat([[Hj[i, v] for v in range(p) if v != 1] for i in range(p) if i != 1])
            pd(Hj, ("spectral", j))
    # pointwise condition (C3): coefficients of y positive, then the value at y = P
    T, B, C = radial_basics(n)
    Mn = X ** n
    points = {l, h, *knots, F(1)}
    for c, s in lines:
        for e, z in lines:
            if s == z:
                continue
            v = 1 + (c - e) / (s - z)
            if l < v < h and all(c - s * (v - 1) <= ff - y * (v - 1) for ff, y in lines):
                points.add(v)
    points = sorted(points)
    base = Mat([row[:p] for row in Q.tolist()[:p]])
    for left, right in zip(points, points[1:]):
        mid = (left + right) / 2
        c, s = min(lines, key=lambda v: v[0] - v[1] * (mid - 1))
        check(all(c - s * (r - 1) <= e - z * (r - 1) for e, z in lines for r in (left, right)), "affine minimum")
        w, wp, wpp = spline_features(knots, top, mid)
        W = [(X ** j - 1) * X ** 2 for j in powers] + w
        J = [B * X ** 2, C * X ** 2] + [(X ** j - Mn - (j - n) * T) * X ** 2 for j in powers[2:]] + w
        L = [2 * dot(W, Q.tolist()[p + i][:p]) + t[i] * X ** 2 for i in range(o)]
        P = [X - X ** 2, (c - s * (X - 1) - 1) * X ** 2] + ([X ** 2] if diff else [])
        ps = dot(beta, wp)
        dps = sum((x * y for x, y in zip(beta, wpp)), F(0))
        cap = X ** 2 / l ** 2 - 1
        pol = [L[0] - (n - 1) * ps, L[0] - (n - 1) * ps + cap * dps] + L[1:]
        val = form(W, base) - sum((t[i] * sign[i] * J[j] for i, j in enumerate(ai)), ZERO) * X ** 2
        val += (nu[0] * (B - lo_r * C) + nu[1] * ((hi_r or 0) * C - B)) * X ** 4
        cost = cap * (form(wp, R) - a * ps * X)
        at1 = left == 1 or right == 1
        if b == 1 and at1:
            pol[2:] = [deflate(q) for q in pol[2:]]
        for ui, A in zip(u, (a, b)):
            fA = (val + (ui * T + g * (C - 1 + A)) * X ** 4 - (1 - A) * dot(J, f) * X ** 2 + A * dot(P, L))
            pair = [-fA, -fA - cost]
            if A == 1 and at1:
                pair = [deflate(q) for q in pair]
            pol.extend(pair)
        for z, q in enumerate(pol):
            positive_on(q, left, right, ("pointwise", z))
    return {"n": n, "a": a, "b": b, "ratio": (lo_r, hi_r), "chord": chord, "l": l, "H": h}


FAMILIES = {
    "poly": check_poly,
    "poly-moment": check_poly_moment,
    "ramp": check_ramp,
    "spline": check_ramp,
    "spline-mixed": check_spline_mixed,
}


# --------------------------------------------------------------------------
# Section 7.7: coverage
# --------------------------------------------------------------------------

def covered_from(group):
    """Least x such that [x, 1] x [0, infinity) is covered by the verified boxes."""
    x = F(1)
    ends = sorted({r["a"] for r in group} | {r["b"] for r in group} | {x}, reverse=True)
    for y in ends[1:]:
        if y >= x:
            continue
        z, done = F(0), False
        for lo, hi in sorted((r["ratio"][0], r["ratio"][1]) for r in group if r["a"] <= y and r["b"] >= x):
            if lo > z:
                break
            if hi is None:
                done = True
                break
            z = max(z, hi)
        if not done:
            break
        x = y
    return x


def main(path):
    data = json.loads(Path(path).read_text())
    count = verify_entropy(data["entropy"])
    h0 = rat(data["entropy"]["h0"])
    print(f"entropy inequalities (A.1)-(A.2): {count} boxes; h_0 > {float(h0)}: passed")
    results = {}
    for rec in data["records"]:
        check(rec["family"] in FAMILIES, ("unknown family", rec.get("family")))
        res = FAMILIES[rec["family"]](rec)
        res["family"] = rec["family"]
        results.setdefault(res["n"], []).append(res)
    check(sorted(results) == list(range(3, 14)), "dimensions 3..13")
    for n in sorted(results):
        group = results[n]
        start = covered_from(group)
        if n <= 4:
            lower = max(r["chord"] for r in group)  # Lemma 3.2, exact
            check(lower >= start, ("coverage", n))
            how = f"chord bound {float(lower):.5f}"
        else:
            vol = entropy_volume(n, h0)  # Proposition 3.3
            check(vol > arb(start), ("coverage", n))
            how = f"entropy bound {vol.str(7, radius=False)}"
        print(f"n={n:2d}: A in [{start}, 1) excluded by {len(group)} certificates; {how}: passed", flush=True)
    print("ALL PASSED")


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).with_name("certificates.json"))
