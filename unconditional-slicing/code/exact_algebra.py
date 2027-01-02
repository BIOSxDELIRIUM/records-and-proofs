"""Exact algebra used in paper.tex (sympy, rational arithmetic only).

 1. Lemma 4.1 (planar lemma): the two-atom identity
        (P0 + S0) - J = p q (1-k)^2 d B / 4,   B = 3 - (m-k) - 4d + d^2 (1+k+m),  m = pk + q,
    for lambda = p*lambda_{kd} + q*lambda_d, lambda_c(x) = min(1, (1-x)/c), derived here from
    scratch by piecewise integration.
 2. Lemma 5.1 (near a cylinder): for the truncated cone sqrt G = 1 - th*u on [0,1] the function
        Delta(th) = (2+S)^2 - 4(1+X) - (24/5) v (1+X)^2
    is positive on (0, th*), th* = 0.0583..., where X(th*) > 0.09; and X, v increase on [0,1].
    The polynomial q of degree 23 in Delta = th q(th)/(1125 (th^2-3th+3)^8 (6th^2-15th+10)^2)
    is printed.
 3. Lemma 6.1: (1 + 3/(2(m+1)))^m >= 4(m+1)^2/(m+2)^2 (equality only at m = 2) for
    2 <= m <= 24, in rationals, and the signs of h' at the end points for these m.
 4. Lemma 6.6: (1-x)^(r+1) (1+y)^s > 1, x = s/(n(r+1)), y = (r+2)/(n(r+1)), n = r+s, for
    2 <= r <= 40, 1 <= s <= 60 (the proof in the paper covers all r >= 2, s >= 1 by hand;
    this is a consistency check).
 5. The moments of the family G*(th, c) (formulas for g1, g2, g3) against direct integration,
    and the monotonicity of sqrt G* in th and c.
Prints OK lines; exits with status 1 on any failure.
"""
import sys
import sympy as sp

R = sp.Rational
fails = []


def ok(name, cond):
    print(("OK   " if cond else "FAIL ") + name)
    if not cond:
        fails.append(name)


x, p, k, d = sp.symbols("x p k d", positive=True)
q = 1 - p

# ---------------------------------------------------------------- 1. two-atom identity
# breakpoints: 1-d <= 1-kd; lambda = 1 on [0,1-d], p + q(1-x)/d on [1-d, 1-kd],
# (1-x)(p/(kd) + q/d) on [1-kd, 1].
pieces = [(sp.Integer(1), 0, 1 - d),
          (p + q * (1 - x) / d, 1 - d, 1 - k * d),
          ((1 - x) * (p / (k * d) + q / d), 1 - k * d, 1)]
area = sum(sp.integrate(f, (x, a, b)) for f, a, b in pieces)
mu = sum(sp.integrate(3 * x**2 * f, (x, a, b)) for f, a, b in pieces)
tau = sum(sp.integrate(f**3, (x, a, b)) for f, a, b in pieces)
eta = sp.simplify(area)
m = p * k + q
ok("area of the two-atom profile is 1 - md/2", sp.simplify(eta - (1 - m * d / 2)) == 0)
P0 = eta * (1 - 2 * eta + 2 * eta**2)
S0 = (3 * eta - 1) / 2
B = 3 - (m - k) - 4 * d + d**2 * (1 + k + m)
lhs = sp.simplify(P0 + S0 - (mu + tau))
rhs = p * q * (1 - k)**2 * d * B / 4
ok("two-atom identity (P0+S0) - (mu+tau) = pq(1-k)^2 d B/4", sp.simplify(sp.expand(lhs - rhs)) == 0)
# one atom (p = 1, i.e. q = 0): trapezoids give equality
ok("P0 + S0 = 2 eta^2 - 2(1-eta)(eta-1/2)^2",
   sp.expand(P0 + S0 - (2 * eta**2 - 2 * (1 - eta) * (eta - R(1, 2))**2)) == 0)
# B >= 0 on the admissible region: spot check on a rational grid (the proof is by hand)
vals = []
for kk in range(0, 11):
    for pp in range(0, 11):
        for dd in range(0, 11):
            kv, pv, dv = R(kk, 10), R(pp, 10), R(dd, 10)
            mv = pv * kv + 1 - pv
            vals.append(3 - (mv - kv) - 4 * dv + dv**2 * (1 + kv + mv))
ok("B >= 0 on a 11^3 rational grid (min %s)" % min(vals), min(vals) >= 0)

# ---------------------------------------------------------------- 2. near-cylinder lemma
th, u = sp.symbols("theta u", nonnegative=True)
G = (1 - th * u)**2                                     # truncated cone, support [0,1]
El = [sp.integrate(j * u**(j - 1) * G, (u, 0, 1)) for j in (1, 2, 3)]
ok("E l, E l^2, E l^3 of the truncated cone",
   [sp.expand(e) for e in El] == [sp.expand(1 - th + th**2 / 3), sp.expand(1 - 4 * th / 3 + th**2 / 2),
                                 sp.expand(1 - 3 * th / 2 + 3 * th**2 / 5)])
rho2 = El[1] / El[0]**2
rho3 = El[2] / El[0]**3
X = rho3 - 1
v = rho2 - 1
S = 3 * (X - v) / (1 + X)
Delta = sp.together((2 + S)**2 - 4 * (1 + X) - R(24, 5) * v * (1 + X)**2)
num, den = sp.fraction(sp.factor(Delta))
num = sp.Poly(sp.expand(num), th)
den = sp.Poly(sp.expand(den), th)
# the denominator has no root in [0,1]
den_roots = [r for r in sp.Poly(den, th).intervals() if r[0][1] >= 0 and r[0][0] <= 1]
ok("denominator of Delta has no root in [0,1]",
   all(den.eval(R(j, 100)) != 0 for j in range(101)) and
   len([1 for (a, b), mult in den.intervals() if b >= 0 and a <= 1]) == 0)
roots = [(a, b) for (a, b), mult in num.intervals(eps=R(1, 10**12)) if b > 0 and a <= 1]
print("     roots of the numerator in (0,1]:", [float(a) for a, b in roots])
ok("numerator of Delta: exactly one root in (0,1]", len(roots) == 1)
a_, b_ = roots[0]
thstar = (a_ + b_) / 2
ok("th* in (0.0583, 0.0585)", R(583, 10000) < a_ and b_ < R(585, 10000))
sign_mid = sp.sign(num.eval(a_ / 2)) * sp.sign(den.eval(a_ / 2))
ok("Delta > 0 on (0, th*)", sign_mid > 0)
Xs = X.subs(th, a_)
ok("X(th*) > 0.09 (value %.5f)" % float(Xs), Xs > R(9, 100))
dX = sp.factor(sp.together(sp.diff(X, th)))
dv = sp.factor(sp.together(sp.diff(v, th)))
print("     dX/dth =", dX)
print("     dv/dth =", dv)


def positive_on_01(expr):
    n_, d_ = sp.fraction(sp.together(expr))
    P, Q = sp.Poly(sp.expand(n_), th), sp.Poly(sp.expand(d_), th)
    no_root = lambda Pl: len([1 for (a, b), mult in Pl.intervals() if b > 0 and a < 1]) == 0
    return no_root(P) and no_root(Q) and sp.sign(P.eval(R(1, 2))) * sp.sign(Q.eval(R(1, 2))) > 0


ok("X increases on (0,1)", positive_on_01(sp.diff(X, th)))
ok("v increases on (0,1)", positive_on_01(sp.diff(v, th)))
ok("X(1) = 17/10 and v(1) = 1/2 (cone)", sp.simplify(X.subs(th, 1) - R(17, 10)) == 0 and
   sp.simplify(v.subs(th, 1) - R(1, 2)) == 0)

_q = sp.Poly(sp.cancel(((2 + S)**2 - 4 * (1 + X) - R(24, 5) * v * (1 + X)**2)
                       * 1125 * (th**2 - 3*th + 3)**8 * (6*th**2 - 15*th + 10)**2 / th), th)
ok("Delta = th q/(1125 (th^2-3th+3)^8 (6th^2-15th+10)^2), q of degree 23 with integer coefficients",
   _q.degree() == 23 and all(c.is_integer for c in _q.all_coeffs()) and
   _q.all_coeffs()[-3:] == [118038951000, -15611079375, 590490000])
ok("q has exactly one root in (0,1]", len([1 for (a, b), mult in _q.intervals() if b > 0 and a <= 1]) == 1)
print("     q (from degree 23 down to 0):", [int(c) for c in _q.all_coeffs()])

# ---------------------------------------------------------------- 3. Lemma 6.1
good1 = all((1 + R(3, 2 * (mm + 1)))**mm >= R(4 * (mm + 1)**2, (mm + 2)**2) for mm in range(2, 25))
eq1 = [mm for mm in range(2, 25) if (1 + R(3, 2 * (mm + 1)))**mm == R(4 * (mm + 1)**2, (mm + 2)**2)]
def h_signs(mm):
    b, r = R(2 * (mm + 1), mm + 2), R(6 * (mm + 1)**2, (mm + 2) * (mm + 3))
    first = lambda y: (3 + R(6, mm)) / y - 2 - R(6, mm)
    second = lambda y2: 3 * b * (1 + R(1, mm)) / y2 - 1 - R(3, mm)
    return first(1) == 1 and first(b) == -R(mm + 4, 2 * (mm + 1)) and second(b * b) == R(1, 2) and second(r) == 0


ok("first inequality for 2 <= m <= 24, equality only at m = 2", good1 and eq1 == [2])
ok("signs of h' at 1, b, sqrt R for 2 <= m <= 24", all(h_signs(mm) for mm in range(2, 25)))
ok("first left side > 4 at m = 25", (1 + R(3, 52))**25 > 4)
ok("m = 1 fails the first inequality (so m >= 2 is needed)", (1 + R(3, 4)) < R(16, 9))

# ---------------------------------------------------------------- 4. Lemma 6.5
allpos = True
for pp in range(2, 41):
    for qq in range(1, 61):
        nn = pp + qq
        xx = R(qq, nn * (pp + 1))
        yy = R(pp + 2, nn * (pp + 1))
        if not (1 - xx)**(pp + 1) * (1 + yy)**qq > 1:
            allpos = False
ok("(1-x)^(p+1)(1+y)^q > 1 for 2<=p<=40, 1<=q<=60", allpos)
ok("p = 2, q = 1: (8/9)^3 (13/9) = 6656/6561", R(8, 9)**3 * R(13, 9) == R(6656, 6561))
ok("p = 1 fails: n = 2 gives a value < 1", (1 - R(1, 4))**2 * (1 + R(3, 4)) < 1)

# ---------------------------------------------------------------- 5. the family G*(th, c)
c = sp.symbols("c", positive=True)
s1 = 1 - th * u                                          # on [0, c]
s2 = (1 - th * c) * (1 - u) / (1 - c)                    # on [c, 1]
gk = [sp.simplify(sp.integrate(j * u**(j - 1) * s1**2, (u, 0, c)) +
                  sp.integrate(j * u**(j - 1) * s2**2, (u, c, 1))) for j in (1, 2, 3)]
yv, wv = 1 - th * c, 1 - c
formulas = [c - th * c**2 + th**2 * c**3 / 3 + yv**2 * wv / 3,
            c**2 - 4 * th * c**3 / 3 + th**2 * c**4 / 2 + 2 * yv**2 * wv * (R(1, 3) - wv / 4),
            c**3 - 3 * th * c**4 / 2 + 3 * th**2 * c**5 / 5 + 3 * yv**2 * wv * (R(1, 3) - wv / 2 + wv**2 / 5)]
ok("g1, g2, g3 of G*(th,c) match the closed forms",
   all(sp.simplify(a - b) == 0 for a, b in zip(gk, formulas)))
# sqrt G* decreasing in th: d/dth of s1 = -u <= 0, of s2 = -c(1-u)/(1-c) <= 0;
# increasing in c: d/dc of s2 = (1-th)(1-u)/(1-c)^2 >= 0 (and s1 does not depend on c).
ok("d s2/dc = (1-th)(1-u)/(1-c)^2", sp.simplify(sp.diff(s2, c) - (1 - th) * (1 - u) / (1 - c)**2) == 0)
ok("sqrt G* is concave: slope -th on [0,c] >= slope -(1-th c)/(1-c) on [c,1]",
   sp.simplify((-th) - (-(1 - th * c) / (1 - c)) - (1 - th) / (1 - c)) == 0)

print("ALL EXACT CHECKS PASSED" if not fails else "FAILURES: %s" % fails)
sys.exit(1 if fails else 0)
