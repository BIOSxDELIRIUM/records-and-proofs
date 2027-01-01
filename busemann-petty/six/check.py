#!/usr/bin/env python3
"""Numerical sanity checks for "The sixth problem of Busemann and Petty in high dimensions".

These checks do not prove the theorems. They test the constants and formulas that the proofs use,
and they look for counterexamples among bodies of revolution. Needs numpy and scipy; a few seconds.
"""
import numpy as np
from math import lgamma, exp, sqrt, pi
from scipy.special import eval_gegenbauer, erf
from scipy.optimize import brentq

integrate = getattr(np, "trapezoid", None) or np.trapz      # the name depends on the version of numpy
bad = 0
def report(name, ok, text=""):
    global bad
    bad += not ok
    print(("ok   " if ok else "FAIL ") + name + ("  " + text if text else ""))

# 1. Multipliers r_k of the spherical Radon transform: r_k is the zonal harmonic of degree k at a right angle.
def r(n, k):
    v = (-1.0) ** (k // 2)
    for j in range(k // 2):
        v *= (2 * j + 1) / (n - 1 + 2 * j)
    return v
err = max(abs(r(n, k) - eval_gegenbauer(k, n / 2 - 1, 0.0) / eval_gegenbauer(k, n / 2 - 1, 1.0))
          for n in (3, 4, 5, 8, 20, 60) for k in (2, 4, 6, 8, 10, 22))
report("multipliers r_k", err < 1e-12, "largest error %.1e" % err)
report("signs and decay", all(r(n, 4) > 0 > r(n, 6) and abs(r(n, k + 2)) < abs(r(n, k)) and abs(r(n, 6)) <= 16 / n**3
                              for n in range(4, 200) for k in (2, 4, 6, 8)))

# 2. Elementary inequalities in the position lemma.
x = np.linspace(-.05, .05, 100001)
z = np.linspace(-1 / 9, 1 / 9, 100001)
report("bounds for exp(2x)", np.min(np.exp(2 * x) - 1 - 2 * x - 1.9 * x * x) > -1e-15 and np.min(1 + 2 * x + 3 * x * x - np.exp(2 * x)) > -1e-15)
report("bound for (1+z)^(-1/2)", np.min(1 - z / 2 + z * z / 2 - (1 + z) ** -.5) > -1e-15)
rng = np.random.default_rng(1)
for n in (40, 80):                                     # the mean of 1/|exp(S)u| is at most 1 - |S|^2/(2n)
    a = rng.normal(size=(n, n)); s = (a + a.T) / 2; s -= np.eye(n) * np.trace(s) / n; s *= .05 / np.linalg.norm(s)
    w = np.linalg.eigvalsh(s); g = rng.normal(size=(200000, n)) ** 2; g /= g.sum(1, keepdims=True)
    q = (g * w).sum(1); m = ((g * np.exp(2 * w)).sum(1) ** -.5 + q).mean()        # q has mean zero and reduces the noise
    report("mean of 1/|exp(S)u|, n=%d" % n, m <= 1 - .0025 / (2 * n), "gain %.3f of |S|^2/(2n)" % ((1 - m) * 2 * n / .0025))

c0 = 2e-5                                              # the constant of Theorem 2
s0 = 8 * sqrt(c0); q0 = 32 * exp(1) * sqrt(2 * c0)     # bound for |S| in Lemma 4, ratio of the series in Step 1
series = 1 + q0**2 / (1 - q0); g4 = series ** .25 / (1 - c0) ** 2; h0 = exp(s0) / (1 - c0)
report("constant c0 = 2e-5", s0 < 1 / 20 and series < 2 and g4 <= 2 and h0 <= 2,
       "|S| <= %.4f, E exp(4f) <= %.3f, |G|_4 <= %.3f, h <= %.3f" % (s0, series, g4, h0))

# 3. Cube intersected with a ball: a uniformly random direction loses a constant factor.
R = sqrt(3)
phi = lambda t: np.exp(-t * t / 2) / sqrt(2 * pi)
Phi = lambda t: (1 + erf(t / sqrt(2))) / 2
def second(l):                                         # E min(l|g|, R)^2 for a standard normal g
    c = R / l
    return l * l * (2 * Phi(c) - 1 - 2 * c * phi(c)) + R * R * 2 * (1 - Phi(c))
l = brentq(lambda t: second(t) - 1, .5, 3)
c = R / l
val = l * (2 * Phi(c) - 1 - 2 * c * phi(c)) + 2 * R * phi(c)
report("cube and ball, limit of h/sqrt(n)", abs(val - .98373) < 1e-4, "%.5f" % val)
report("elementary constant sqrt(pi/6)", abs(sqrt(pi / 6) - .7236) < 1e-4)

# 4. The inequality itself for bodies of revolution: max h(u)|K cap u^perp| divided by its value for the ball.
def ratio(n, rho, m=3001):
    ph = np.linspace(0, pi / 2, m); co = np.cos(ph); rr = rho(co)
    w = np.sin(ph) ** (n - 2); w /= integrate(w, ph); vol = integrate(rr ** n * w, ph)
    t = (np.arange(1500) + .5) / 1500; k = (1 - t * t) ** ((n - 4) / 2); k /= k.sum()
    g = (rr ** (n - 1))[::-1]; cc = co[::-1]; best = 0
    for p in np.linspace(0, pi / 2, 361):
        best = max(best, np.max(rr * np.cos(ph - p)) * (np.interp(np.sin(p) * t, cc, g) * k).sum() / vol)
    return best
P = lambda n, k, y: eval_gegenbauer(k, n / 2 - 1, y) / eval_gegenbauer(k, n / 2 - 1, 1.0)
low = (9, None)
report("ball", all(abs(ratio(n, lambda y: 0 * y + 1) - 1) < 1e-4 for n in (4, 10, 40)))
for n in (4, 6, 10, 20, 40):
    for k in (4, 6, 8, 10):
        for e in (.02, -.02, .2, -.2):                 # |e| / k^2 keeps the perturbation convex
            v = ratio(n, lambda y: 1 + e / k**2 * P(n, k, y)); low = min(low, (v, "ball + harmonic, n=%d k=%d e=%g" % (n, k, e)))
    for a in (.2, .4, .6, .8):
        for name, f in (("slab", lambda y: np.minimum(1, a / np.maximum(y, 1e-12))),
                        ("double cone", lambda y: 1 / (np.sqrt(1 - y * y) + y * a)),
                        ("ball and tangent cone", lambda y: np.where(y > a, 1 / (np.sqrt(np.maximum(0, 1 - y * y)) * sqrt(1 - a * a) + y * a), 1))):
            v = ratio(n, f); low = min(low, (v, "%s, n=%d a=%g" % (name, n, a)))
report("no tested body of revolution below the ball", low[0] > 1 - 1e-4, "smallest ratio %.6f (%s)" % low)
print("all checks passed" if not bad else "%d checks FAILED" % bad)
raise SystemExit(bad > 0)
