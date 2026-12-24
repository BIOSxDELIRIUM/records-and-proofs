#!/usr/bin/env python3
"""Checks, in exact arithmetic, a certificate for

    THEOREM.  There are 63 subspaces of dimension 4 of R^12 whose orthogonal projections satisfy
              tr(P_i P_j) = 40/31 for all i != j,
    that is, all squared chordal distances equal the simplex bound 84/31.

Standard library only; every number that enters a decision is a Python integer or a Fraction.
Usage: python3 verify63.py cert63.json          The last line is THEOREM VERIFIED or FAILED.

THE MODEL.  R^12 is Q(z)^2 tensored with R, z a primitive 9th root of unity, basis 1,z,...,z^5 in each
copy, with the trace form <x,y> = sum Tr(x_k conj(y_k)).  Its Gram matrix G is an integer matrix with
3 I <= G <= 9 I (Gershgorin).  a = multiplication by z and b = the automorphism z -> z^4 are integer
matrices preserving G, they generate the group H = Z9 x| Z3 of order 27.  A subspace is the column space
of a 12 x 4 matrix Y; its projection (orthogonal for G) is P = Y (Y^T G Y)^-1 Y^T G, rational for rational Y.

THE 63 SUBSPACES.  h Y1 and h Y2 for h in H (27 each) and h Y3 for h in H / <a^3> (9), where
Y3 = [v1, k(1+2a^3)v1, v2, k(1+2a^3)v2] has a column space invariant under a^3 by construction
(k is a fixed rational slightly below 1/sqrt(3), so that the columns are nearly orthonormal).

THE EQUATIONS.  H permutes the unordered pairs of subspaces; F_k = tr(P_p P_q) - 40/31 for one pair (p,q)
of each orbit k.  D = sum of all 63 projections minus 21 I commutes with H.  Because D is G-self-adjoint,
commutes with H and has trace 0, it lies in a 3-dimensional space, so D = 0 is the 3 equations
tr(E_a D) = 0 for the three self-adjoint commuting operators E_a below.  For a subspace p of the orbit x:
sum_{q != p} (tr(P_p P_q) - 40/31) = tr(P_p D).  Hence if D = 0 and all F_k vanish except three chosen
orbits R whose 3 x 3 incidence matrix (with the three subspace orbits x) is invertible, then the three
remaining F_k vanish too.  So it is enough to solve 72 pair equations and 3 equations D = 0.

THE PROOF OF SOLVABILITY (Newton-Kantorovich, underdetermined).  Unknowns x = (Y1, Y2, v1, v2) in R^120,
equations E(x) in R^75, centre x0 and A = J~^T S (J~ = Jacobian at x0 rounded to 30 digits, S a rational
symmetric matrix).  Solve g(y) = E(x0 + A y) = 0.  With delta >= |I - E'(x0) A| and alpha >= |A|, and L a
Lipschitz constant of E' on the ball, y -> y - g(y) maps the ball |y| <= r into itself and contracts if
q = delta + L alpha^2 r < 1 and |E(x0)| <= (1-q) r.  Its fixed point is an exact solution.
Bounds for L: write Y' = R Y with R^T R = G (orthonormal coordinates) and P(Y') the orthogonal projection.
For s = smallest singular value of Y' one has |dP[h]|_F <= sqrt(2) |h|/s and |d2P[h,h]|_F <= 6 |h|^2/s^2,
hence for f = tr(P(Y'_p) P(Y'_q)) with 4-dimensional subspaces
|d2f| <= (6*2*(h_p^2 + h_q^2) + 4 h_p h_q)/s^2.  Here h_p = |R dY_x|_F (h is an isometry), and
|R dY_x|^2 <= 9 |dY_x|^2 for Y1, Y2 and <= 18 (|dv1|^2 + |dv2|^2) for Y3 (a^3 is an isometry).  So
h_p^2 + h_q^2 <= 36 |dx|^2 and h_p h_q <= 18 |dx|^2: |d2 F_k| <= (12*36 + 4*18) |dx|^2/s^2 = 504 |dx|^2/s^2.
For g_a = tr(E_a D)/100 = sum_x w_x tr(E_a P_x)/100 with w = (27, 27, 9):
|d2 g_a| <= (sum_x w_x h_x^2) 6 |E_a|/(100 s^2) with |E_a|^2 = tr(E_a E_a) and h_x^2 <= 18 |dx|^2,
and sum_x w_x h_x^2 <= 27 * (9+9) |dx|^2 + 9*18 |dx|^2 <= 648 |dx|^2.
"""
import json
import sys
import time
from fractions import Fraction
from math import gcd, isqrt

M_, N_, COUNT = 12, 4, 63
C = Fraction(40, 31)
JDIGITS = 30
# rational number just below 1/sqrt(3)
KAPPA = Fraction(isqrt(10**80 // 3), 10**40)


class Reject(Exception):
    pass


def need(cond, why):
    if cond is not True:
        raise Reject(why)


def mm(a, b):
    cols = list(zip(*b))
    return [[sum(x * y for x, y in zip(r, c)) for c in cols] for r in a]


def tp(a):
    return [list(c) for c in zip(*a)]


def eye(n, s=1):
    return [[s if i == j else 0 for j in range(n)] for i in range(n)]


def sub(a, b):
    return [[x - y for x, y in zip(r, s)] for r, s in zip(a, b)]


def sqrt_up(x, digits=60):
    x = Fraction(x)
    return Fraction(isqrt(x.numerator * 10**(2 * digits) // x.denominator) + 1, 10**digits)


def sci(x):
    """x >= 0 in scientific notation (display only)."""
    x = Fraction(x)
    if x == 0:
        return '0'
    e = 0
    while x >= 10:
        x /= 10
        e += 1
    while x < 1:
        x *= 10
        e -= 1
    if round(float(x), 3) >= 10:
        x /= 10
        e += 1
    return '%.3fe%+d' % (float(x), e)


# ---------------------------------------------------------------- the model

def power_of_z(k):
    k %= 9
    v = [0] * 6
    if k < 6:
        v[k] = 1
    else:
        v[k - 6] -= 1
        v[k - 3] -= 1          # z^6 = -z^3 - 1
    return v


def block2(x):
    z = [0] * 6
    return [row + z for row in x] + [z + row for row in x]


def model():
    a6 = tp([power_of_z(k + 1) for k in range(6)])
    b6 = tp([power_of_z(4 * k) for k in range(6)])
    g6 = [[6 if (i - j) % 9 == 0 else (-3 if (i - j) % 9 in (3, 6) else 0) for j in range(6)] for i in range(6)]
    a, b, g = block2(a6), block2(b6), block2(g6)
    for x in (a, b):
        need(mm(tp(x), mm(g, x)) == g, 'generator is not an isometry')
    # Gershgorin: diagonal 6, at most one off-diagonal entry of size 3 in a row
    need(all(g[i][i] == 6 and sum(abs(g[i][j]) for j in range(12) if j != i) <= 3 for i in range(12)), 'Gram bounds')
    elements = [eye(12)]
    frontier = [eye(12)]
    while frontier:
        new = []
        for x in frontier:
            for gen in (a, b):
                y = mm(gen, x)
                if y not in elements:
                    elements.append(y)
                    new.append(y)
        frontier = new
        need(len(elements) <= 27, 'group is too large')
    need(len(elements) == 27, 'group order')
    return a, b, g, elements


def structure(elements, a):
    """Subspaces (x, h) and the orbits of the group on unordered pairs of them."""
    index = lambda m: elements.index(m)
    table = [[index(mm(x, y)) for y in elements] for x in elements]
    a3 = index(mm(a, mm(a, a)))
    centre = [0, a3, table[a3][a3]]
    need(len(set(centre)) == 3 and table[centre[2]][a3] == 0, 'a^3 does not have order 3')

    def plane(x, h):
        return (x, h) if x < 2 else (x, min(table[h][c] for c in centre))
    planes = sorted({plane(x, h) for x in range(3) for h in range(27)})
    need(len(planes) == COUNT, 'number of subspaces')
    number = {p: i for i, p in enumerate(planes)}
    action = [[number[plane(x, table[g][h])] for (x, h) in planes] for g in range(27)]
    orbit_of, reps = {}, []
    for i in range(COUNT):
        for j in range(i + 1, COUNT):
            if (i, j) not in orbit_of:
                for g in range(27):
                    orbit_of[tuple(sorted((action[g][i], action[g][j])))] = len(reps)
                reps.append((i, j))
    need(len(orbit_of) == COUNT * (COUNT - 1) // 2, 'not all pairs covered')
    # incidence matrix of the vertex relations
    firsts = [number[plane(x, 0)] for x in range(3)]
    incidence = [[0] * len(reps) for _ in range(3)]
    for x in range(3):
        p = firsts[x]
        for q in range(COUNT):
            if q != p:
                incidence[x][orbit_of[tuple(sorted((p, q)))]] += 1
    return planes, reps, incidence


def det3(m):
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))


def rank(rows):
    """Rank over the rationals of a list of integer rows (fraction-free elimination)."""
    rows = [list(r) for r in rows if any(r)]
    n = 0
    while rows:
        col = min(next(i for i, v in enumerate(r) if v) for r in rows)
        pivot = next(r for r in rows if r[col])
        rows.remove(pivot)
        new = []
        for r in rows:
            if r[col]:
                r = [pivot[col] * u - r[col] * v for u, v in zip(r, pivot)]
                g = 0
                for v in r:
                    g = gcd(g, v)
                if g > 1:
                    r = [v // g for v in r]
            if any(r):
                new.append(r)
        rows = new
        n += 1
    return n


def commutant_dimension(a, b, g):
    """Dimension of the space of G-self-adjoint 12 x 12 matrices commuting with a and b."""
    basis = []
    for i in range(12):
        for j in range(12):
            e = [[int(r == i and c == j) for c in range(12)] for r in range(12)]
            ge = mm(g, e)
            image = sub(mm(e, a), mm(a, e)) + sub(mm(e, b), mm(b, e)) + sub(ge, tp(ge))
            basis.append([v for row in image for v in row])
    return 144 - rank(tp(basis))


def commutant(a, b, g, elements):
    """Three G-self-adjoint operators commuting with the group, traceless and linearly independent."""
    a3 = mm(a, mm(a, a))
    a6 = mm(a3, a3)
    z6 = [[0] * 6 for _ in range(6)]
    i6 = eye(6)
    w = [r[:6] for r in a3[:6]]          # multiplication by w = z^3 on one copy
    wbar = [r[:6] for r in a6[:6]]       # multiplication by conj(w)

    def blocks(p, q, r, s):
        return [x + y for x, y in zip(p, q)] + [x + y for x, y in zip(r, s)]
    minus = [[-v for v in row] for row in i6]
    es = [blocks(i6, z6, z6, minus), blocks(z6, i6, i6, z6), blocks(z6, w, wbar, z6)]
    for e in es:
        need(all(mm(e, h) == mm(h, e) for h in (a, b)), 'E does not commute with the group')
        ge = mm(g, e)
        need(ge == tp(ge), 'E is not self-adjoint')
        need(sum(e[i][i] for i in range(12)) == 0, 'E has a trace')
    # together with the identity they are a basis: the space has dimension exactly 4
    need(commutant_dimension(a, b, g) == 4, 'the self-adjoint commutant has another dimension')
    gram = [[sum(mm(x, y)[i][i] for i in range(12)) for y in es] for x in es]
    need(det3(gram) != 0, 'the trace pairing of the E is degenerate')
    return es


# ---------------------------------------------------------------- exact projections and gradients

def adjugate(a):
    n = len(a)
    b = eye(n)
    for k in range(1, n + 1):
        ab = mm(a, b)
        coeff = -sum(ab[i][i] for i in range(n)) // k
        if k < n:
            b = [[ab[i][j] + (coeff if i == j else 0) for j in range(n)] for i in range(n)]
    adj = [[(-1)**(n - 1) * v for v in row] for row in b]
    det = (-1)**n * coeff
    need(mm(a, adj) == eye(n, det), 'adjugate identity')
    return adj, det


class Sub:
    """Column space of y / 10^digits (y an integer 12 x 4 matrix): projection p / d."""

    def __init__(self, y, g, one):
        self.y = y
        self.one = one
        m = mm(tp(y), mm(g, y))
        self.gram_error2 = Fraction(sum((m[i][j] - (one * one if i == j else 0))**2 for i in range(4) for j in range(4)), one**4)
        need(self.gram_error2 < Fraction(1, 4), 'a basis is not nearly orthonormal')
        self.adj, self.d = adjugate(m)
        need(self.d > 0, 'Gram determinant')
        self.p = mm(y, mm(self.adj, mm(tp(y), g)))
        need(mm(self.p, self.p) == [[self.d * v for v in r] for r in self.p], 'projection is not idempotent')
        need(sum(self.p[i][i] for i in range(12)) == 4 * self.d, 'projection has the wrong rank')
        gp = mm(g, self.p)
        need(gp == tp(gp), 'projection is not self-adjoint')


def parse(cert):
    digits = cert['digits']
    need(type(digits) is int and 20 <= digits <= 200, 'digits')
    one = 10**digits

    def matrix(x, rows, cols):
        need(type(x) is list and len(x) == rows and all(type(r) is list and len(r) == cols for r in x), 'shape')
        need(all(type(v) is int and abs(v) <= 10 * one for r in x for v in r), 'entries')
        return x
    y1 = matrix(cert['Y1'], 12, 4)
    y2 = matrix(cert['Y2'], 12, 4)
    v1 = matrix([cert['v1']], 1, 12)[0]
    v2 = matrix([cert['v2']], 1, 12)[0]
    return digits, one, y1, y2, v1, v2


def third(v1, v2, a3):
    """Exact integer matrix den * [V1, k (1+2a^3) V1, V2, k (1+2a^3) V2] for k = num/den."""
    num, den = KAPPA.numerator, KAPPA.denominator
    cols = []
    for v in (v1, v2):
        av = [sum(x * y for x, y in zip(r, v)) for r in a3]
        cols.append([den * x for x in v])
        cols.append([num * (x + 2 * y) for x, y in zip(v, av)])
    return tp(cols)


class System:
    def __init__(self, cert):
        self.a, self.b, self.g, self.elements = model()
        self.planes, self.reps, self.incidence = structure(self.elements, self.a)
        self.es = commutant(self.a, self.b, self.g, self.elements)
        removed = cert['removed']
        need(type(removed) is list and len(removed) == 3 and len(set(removed)) == 3
             and all(type(k) is int and 0 <= k < len(self.reps) for k in removed), 'removed classes')
        need(det3([[self.incidence[x][k] for k in removed] for x in range(3)]) != 0,
             'the three removed equations do not follow from the others')
        self.kept = [k for k in range(len(self.reps)) if k not in removed]
        need(len(self.kept) == len(self.reps) - 3, 'kept classes')
        self.a3 = mm(self.a, mm(self.a, self.a))
        self.inverse_elements = [self.elements[next(j for j in range(27) if mm(self.elements[i], self.elements[j]) == eye(12))]
                                 for i in range(27)]

    def evaluate(self, digits, one, y1, y2, v1, v2, jacobian=True):
        """Residuals (exact Fractions) and, if wanted, the Jacobian rounded to 10^-JDIGITS (integers)."""
        g = self.g
        y3 = third(v1, v2, self.a3)
        subs = [Sub(y1, g, one), Sub(y2, g, one), Sub(y3, g, one * KAPPA.denominator)]
        els, inv = self.elements, self.inverse_elements
        need(mm(self.a3, mm(subs[2].p, mm(self.a3, self.a3))) == subs[2].p, 'the third subspace is not invariant under a^3')
        cache = {}

        def moved(x, h):          # numerator of the projection onto h Y_x (denominator subs[x].d)
            if (x, h) not in cache:
                cache[x, h] = mm(els[h], mm(subs[x].p, inv[h]))
            return cache[x, h]
        residual, rows = [], []
        scale = 10**JDIGITS
        # transpose of k (1 + 2 a^3), times the denominator of k
        chain = tp([[KAPPA.numerator * ((i == j) + 2 * self.a3[i][j]) for j in range(12)] for i in range(12)])

        def gradient(x, q, dq):
            """2 G (I - P_x) Q Y_x (Y_x^T G Y_x)^-1 for Q = q / dq, as integers over 10^-JDIGITS (floor)."""
            s = subs[x]
            left = sub(eye(12, s.d), s.p)
            num = mm(g, mm(left, mm(q, mm(s.y, s.adj))))
            den = s.d * s.d * dq
            return [[(2 * scale * s.one * v) // den for v in row] for row in num]

        def pack(grads):          # gradient with respect to (Y1, Y2, v1, v2), a vector of length 120
            vec = []
            for x in (0, 1):
                m = grads.get(x)
                vec.extend([m[i][j] if m else 0 for i in range(12) for j in range(4)])
            m = grads.get(2)
            if m:
                cols = tp(m)
                for c, cc in ((0, 1), (2, 3)):
                    rot = [sum(r * v for r, v in zip(row, cols[cc])) // KAPPA.denominator for row in chain]
                    vec.extend([u + v for u, v in zip(cols[c], rot)])
            else:
                vec.extend([0] * 24)
            return vec

        for k in self.kept:
            i, j = self.reps[k]
            (x, h), (y, f) = self.planes[i], self.planes[j]
            p, q = moved(x, h), moved(y, f)
            t = sum(p[r][c] * q[c][r] for r in range(12) for c in range(12))
            residual.append(Fraction(t, subs[x].d * subs[y].d) - C)
            if jacobian:
                grads = {}
                for (xx, hh, yy, ff) in ((x, h, y, f), (y, f, x, h)):
                    qq = mm(inv[hh], mm(moved(yy, ff), els[hh]))
                    gr = gradient(xx, qq, subs[yy].d)
                    grads[xx] = [[u + v for u, v in zip(r, s)] for r, s in zip(grads[xx], gr)] if xx in grads else gr
                rows.append(pack(grads))
        for e in self.es:
            total = Fraction(0)
            grads = {}
            for x, w in ((0, 27), (1, 27), (2, 9)):
                s = subs[x]
                total += w * Fraction(sum(e[r][c] * s.p[c][r] for r in range(12) for c in range(12)), s.d)
                if jacobian:
                    gr = gradient(x, e, 1)
                    grads[x] = [[(w * v) // 100 for v in row] for row in gr]
            residual.append(total / 100)
            if jacobian:
                rows.append(pack(grads))
        return residual, rows, subs


def derivative_test(system, digits, one, y1, y2, v1, v2, rows):
    """The Jacobian is written out by hand above; compare it with exact central differences of the exact
    residuals along a few directions (step 10^-25, so the difference quotient is good to about 10^-45)."""
    h_exp = 25
    step = 10**(digits - h_exp)
    worst = Fraction(0)
    for seed in (1, 2, 3):
        direction = [((seed * 7919 + 104729 * k) % 5) - 2 for k in range(120)]
        points = []
        for sign in (1, -1):
            z1 = [[y1[i][j] + sign * step * direction[4 * i + j] for j in range(4)] for i in range(12)]
            z2 = [[y2[i][j] + sign * step * direction[48 + 4 * i + j] for j in range(4)] for i in range(12)]
            u1 = [v1[i] + sign * step * direction[96 + i] for i in range(12)]
            u2 = [v2[i] + sign * step * direction[108 + i] for i in range(12)]
            points.append(system.evaluate(digits, one, z1, z2, u1, u2, jacobian=False)[0])
        for plus, minus, row in zip(points[0], points[1], rows):
            quotient = (plus - minus) * Fraction(10**h_exp, 2)
            exact = Fraction(sum(a * d for a, d in zip(row, direction)), 10**JDIGITS)
            worst = max(worst, abs(quotient - exact))
    need(worst < Fraction(1, 10**24), 'the derivative does not match the residuals')
    return worst


def verify(cert, say=print):
    need((COUNT - 1) * C == N_ * Fraction(COUNT * N_, M_) - N_, 'the target value does not fit a tight frame')
    system = System(cert)
    say('group of order %d, %d subspaces, %d orbits of pairs; %d pair equations + 3 equations D = 0, 120 unknowns'
        % (len(system.elements), len(system.planes), len(system.reps), len(system.kept)))
    size = len(system.kept) + 3
    digits, one, y1, y2, v1, v2 = parse(cert)
    t0 = time.time()
    residual, rows, subs = system.evaluate(digits, one, y1, y2, v1, v2)
    say('exact residuals and Jacobian computed in %.0f s' % (time.time() - t0))
    say('derivative check: |difference quotient - J d| <= %s' % sci(derivative_test(system, digits, one, y1, y2, v1, v2, rows)))
    eta = sqrt_up(sum(r * r for r in residual), 80)
    say('eta   = |E(x0)|             <= %s' % sci(eta))
    sdig = cert['inverse_digits']
    need(type(sdig) is int and 0 <= sdig <= 60, 'inverse_digits')
    lower = cert['inverse']
    need(type(lower) is list and len(lower) == size, 'inverse size')
    for k, row in enumerate(lower):
        need(type(row) is list and len(row) == k + 1 and all(type(v) is int for v in row), 'inverse row')
    S = [lower[k] + [lower[l][k] for l in range(k + 1, size)] for k in range(size)]
    jscale = 10**JDIGITS
    K = mm(rows, tp(rows))
    KS = mm(K, S)
    unit = jscale * jscale * 10**sdig
    delta_tilde = sqrt_up(Fraction(sum((KS[i][j] - (unit if i == j else 0))**2 for i in range(size) for j in range(size)), unit * unit))
    # |J - J~|_F: every entry is off by less than a few units (floor taken at most 3 times and combined)
    eps = sqrt_up(Fraction(size * 120 * 100, jscale * jscale))
    norm_S = sqrt_up(Fraction(sum(v * v for r in S for v in r), 10**(2 * sdig)))
    # The solution is sought as x = x0 + A y with A = J~^T S (120 x 75), a fixed point of y -> y - E(x0 + A y).
    # |A|^2 = |S J~ J~^T S| = |S (K S)| <= |S| |K S| <= |S| (1 + delta~)   (S is symmetric, K = J~ J~^T).
    # So the bound for |A| is the SQUARE ROOT of |S| (1 + delta~); no separate bound on |J~| is needed.
    alpha = sqrt_up(norm_S * (1 + delta_tilde))
    delta = delta_tilde + eps * alpha
    say('delta = |I - J A|           <= %s' % sci(delta))
    say('alpha = |A|                 <= %s' % sci(alpha))
    need(type(cert['radius_exponent']) is int and 5 <= cert['radius_exponent'] <= 500, 'radius exponent')
    r = Fraction(1, 10**cert['radius_exponent'])
    mu = sqrt_up(max(s.gram_error2 for s in subs))
    # smallest singular value on the ball: Y'^T Y' = Y^T G Y, and |R dY| <= sqrt(18) |dx|
    s0 = 1 - mu                               # sqrt(1 - mu) >= 1 - mu
    s = s0 - 5 * alpha * r                    # sqrt(18) < 5
    need(s > Fraction(1, 2), 'ball too large: a subspace could degenerate')
    say('mu    = max |Y^T G Y - I|   <= %s,   smallest singular value on the ball >= %s' % (sci(mu), sci(s)))
    e_norm = max(sqrt_up(sum(e[i][j] * e[j][i] for i in range(12) for j in range(12))) for e in system.es)
    L_pair = Fraction(504) / s**2
    L_tight = Fraction(648 * 6) * e_norm / 100 / s**2
    L = sqrt_up((size - 3) * L_pair**2 + 3 * L_tight**2)
    say('L     = Lipschitz const E\'  <= %s' % sci(L))
    q = delta + L * alpha**2 * r
    say('r     = radius               = %s' % sci(r))
    say('q     = delta + L alpha^2 r <= %s' % sci(q))
    need(q < 1, 'no contraction')
    say('eta   <= (1 - q) r ?         %s <= %s' % (sci(eta), sci((1 - q) * r)))
    need(eta <= (1 - q) * r, 'the residual is too large for this radius')
    say('Hence the %d equations have an exact solution within distance %s of the centre.' % (size, sci(alpha * r)))
    say('All 63 subspaces are then pairwise at tr(P_i P_j) = 40/31 (squared chordal distance 4 - 40/31 = 84/31),')
    say('and they are pairwise different because 40/31 < 4.')


def main():
    try:
        with open(sys.argv[1], encoding='ascii') as f:
            cert = json.load(f, parse_float=lambda t: (_ for _ in ()).throw(Reject('non-integer in certificate')))
        verify(cert)
    except Exception as e:
        print('rejected: %s: %s' % (type(e).__name__, e))
        print('FAILED')
        return 1
    print('THEOREM VERIFIED')
    return 0


if __name__ == '__main__':
    sys.exit(main())
