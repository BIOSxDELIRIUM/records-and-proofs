"""Writes data/family4.json: follows the solution (w, zeta) of famC over t in [0,1/3]. Search only; verify.py checks the result."""
import sys, os, json
from math import sqrt
from fractions import Fraction as Fr
H = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, H); import verify as V
def sol(t, w, ze):
    for _ in range(50):
        A, B, X = V.famC(V.D(t, [0., 0.]), V.D(w, [1., 0.]), V.D(ze, [0., 1.])); d = A.g[0] * B.g[1] - A.g[1] * B.g[0]
        w -= (A.v * B.g[1] - B.v * A.g[1]) / d; ze -= (B.v * A.g[0] - A.v * B.g[0]) / d
    return w, ze, max(abs(A.v), abs(B.v)), [x.v for x in X]
from math import cos, sin
ph, rs = .44351, .621239; s = sin(ph) / (2 * sqrt(2)); w = 3 * s / (cos(ph) + s); t = 1 / 3; z = rs * (1 - sqrt(2 / 3)) * sqrt(8 / 3) / t; ze = (z - .5) / t
print(w, ze, sol(t, w, ze))
n = int(sys.argv[1]); mul = float(sys.argv[2]); st = {}
w, ze, _, _ = sol(t, w, ze)
for i in range(2 * n, -1, -1): w, ze, e, X = sol(i / (6 * n), w, ze); assert e < 1e-12, (i, e); st[i] = (w, ze); (i % max(1, n // 5) == 0) and print(i / (6 * n), w, ze, X)
rows = []
for i in range(n):
    a, m, b = st[2 * i], st[2 * i + 1], st[2 * i + 2]; r = [mul * max(abs(a[c] - m[c]), abs(b[c] - m[c])) + 1e-7 for c in (0, 1)]
    rows.append([str(Fr(i, 3 * n)), str(Fr(i + 1, 3 * n)), '%.8f' % m[0], '%.8f' % m[1], '%.8f' % r[0], '%.8f' % r[1]])
print('check', V.checkC(rows))
json.dump(rows, open(os.path.join(H, 'data', 'family4.json'), 'w'), indent=0)
