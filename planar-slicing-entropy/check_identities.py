#!/usr/bin/env python3
"""Symbolic checks (sympy) of the algebraic identities used in Sections 4 and 7 of the paper.
Each line printed must end with 0 (or True).  Runs in a few seconds."""
import sympy as sp

t, y, z, D, p, h, I, Ap = sp.symbols('t y z D p h I Ap', positive=True)
s = sp.symbols('s', positive=True)
E = sp.exp(-t)

# Lemma 4.1: (I_t e^{h_t/2})' = e^{-t} A' (1 + G(t, h_t)), given I' = e^{-t}A', h' = (t-h) e^{-t} A'/I
G = sp.exp(h / 2) * (1 + (t - h) / 2) - 1
lhs = E * Ap * sp.exp(h / 2) + I * sp.exp(h / 2) * ((t - h) * E * Ap / I) / 2
print('Lemma 4.1, derivative of I e^{h/2}:', sp.simplify(lhs - E * Ap * (1 + G)))

# Lemma 4.3, (4.2): t y' = Y(t,y,z) for y = beta/D, using the equations of Lemma 4.2 and g_1 = 1 - e^{-t}
beta = y * D
tbeta = 2 * z * (1 + beta) * (1 - E * (1 + beta) ** 2)
mD = 2 * (1 + D) * (1 - E * (1 + D) ** 2) / D
v0, v1, v2 = 2 * (1 - E) / D, 6 * E * D, 2 * E * D ** 2
Y = -mD * (1 - z) * y + z * (1 - y) * (v0 + v1 * y + v2 * (y + y ** 2))
print('Lemma 4.3, t y\' - Y:', sp.simplify(sp.expand(tbeta / D - y * mD - Y)))

# F_t(p) = E(1 - (p/2)(1 - (Z^t)/t))^2 with E(Z^t) = g1, E(Z^t)^2 = 2 g2
g1, g2 = sp.symbols('g1 g2')
Ft = (1 - p / 2) ** 2 + (1 - p / 2) * p * g1 / t + p ** 2 * 2 * g2 / (4 * t ** 2)
print('F_t formula:', sp.simplify(sp.expand(Ft - (1 - (1 - g1 / t) * p + (1 - 2 * g1 / t + 2 * g2 / t ** 2) * p ** 2 / 4))))

# m_H = t H'/H = (t/H - 1) e^{-t} t^2 / g_2 with H = 2 g_3/g_2, and m_D = 2(1 + 1/D) g5/g4 with D = t^2/sqrt(24 g4) - 1
def gj(j):
    return 1 - sp.exp(-t) * sum(t ** i / sp.factorial(i) for i in range(j))
G2, G3, G4, G5 = gj(2), gj(3), gj(4), gj(5)
H = 2 * G3 / G2
print('m_H formula:', sp.simplify(t * sp.diff(H, t) / H - (t / H - 1) * sp.exp(-t) * t ** 2 / G2))
Dt = t ** 2 / sp.sqrt(24 * G4) - 1
print('m_D formula (at t = 1/3, 2, 7):',
      [sp.N(t * sp.diff(Dt, t) / Dt - 2 * (1 + 1 / Dt) * G5 / G4, 40, subs={t: v}) for v in (sp.Rational(1, 3), 2, 7)])
print('24 g_4/t^4 = int_0^1 4 s^3 e^{-ts} ds:', sp.simplify(24 * G4 / t ** 4 - sp.integrate(4 * s ** 3 * sp.exp(-t * s), (s, 0, 1))))
print('t D\' = 2(1+D)(1 - e^{-t}(1+D)^2):',
      [sp.N(t * sp.diff(Dt, t) - 2 * (1 + Dt) * (1 - sp.exp(-t) * (1 + Dt) ** 2), 40, subs={t: v}) for v in (sp.Rational(1, 3), 2, 7)])

# Section 7: dG/dh = e^{h/2}(t-h)/4 and d/dt [G(t,h)/t] = (1 - e^{h/2}(1 - h/2))/t^2
print('dG/dh:', sp.simplify(sp.diff(G, h) - sp.exp(h / 2) * (t - h) / 4))
print('d/dt (G/t):', sp.simplify(sp.diff(G / t, t) - (1 - sp.exp(h / 2) * (1 - h / 2)) / t ** 2))

# Section 7: p/F(p) with F = 1 - u p + v p^2 has second derivative 2(u - 3vp + v^2 p^3)/F^3
u, v = sp.symbols('u v')
F = 1 - u * p + v * p ** 2
print('(p/F)\'\':', sp.simplify(sp.diff(p / F, p, 2) - 2 * (u - 3 * v * p + v ** 2 * p ** 3) / F ** 3))

# Equality case: uniform law on [-1,1]^2 has h = log 4 and Cov = I/3, so h - log 12 - (1/2) log det Cov = 0
print('square:', sp.simplify(sp.log(4) - sp.log(12) - sp.Rational(1, 2) * sp.log(sp.Rational(1, 9))))
