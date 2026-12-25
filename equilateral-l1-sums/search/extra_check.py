"""Extra checks, not part of the proof: interval class against exact fractions; recipe of blocks for many (a,b); spectrum of the whole Gram matrix (numpy)."""
import sys, os, random
from fractions import Fraction as F

if not __debug__:
    raise SystemExit('run this without -O: its checks are assert statements')
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__)))); import verify as V
rn = random.Random(5); lo = lambda x: F(x.lo, V.ONE); hi = lambda x: F(x.hi, V.ONE)
for _ in range(20000):
    e = [sorted(F(rn.randint(-10 ** 6, 10 ** 6), rn.randint(1, 10 ** rn.randint(1, 9))) for _ in range(2)) for _ in range(2)]; X, Y = (V.hull(*p) for p in e)
    x, y = (p[0] + (p[1] - p[0]) * F(rn.randint(0, 8), 8) for p in e)
    for Z, z in ((X + Y, x + y), (X - Y, x - y), (X * Y, x * y), (-X, -x)): assert lo(Z) <= z <= hi(Z)
    if Y.lo > 0 or Y.hi < 0: Z = X / Y; assert lo(Z) <= x / y <= hi(Z)
    if X.lo >= 0: Z = X.sqrt(); assert Z.lo >= 0 and lo(Z) ** 2 <= x <= hi(Z) ** 2
n = 0
for a in range(1, 301):
    for b in range(a + 1, 6 * a + 20):
        q, L, r, e = V.recipe(a, b); k = {'5': (5, 10), '4': (4, 4 * q), '3': (3, 5), 's%d' % q: (1, q - 1)}; K = [k[x] for x in L]
        assert L and e == q + 1 and r <= (2 if q == 2 else 3) and sum(x for x, _ in K) + r == a + 1 and sum(y for _, y in K) + r * q == b and (q == 2 or not {'3', '5'} & set(L)) and (q > 2 or '4' not in L); n += 1
print('intervals ok; recipes ok for %d pairs' % n)
import numpy as np
for name, B, Q2 in [('(3,5)', V.cert_block('block_3_5.json'), .25), ('(5,10)', V.cert_block('block_5_10.json'), .25)] + [('(4,%d)' % (4 * q), V.famC_block(q), (q - 1) / (2 * q)) for q in (3, 4, 5, 6, 7, 10, 20, 50)]:
    X = np.array([x for x, _ in B[3]]); G = Q2 - .5 * (1 - np.linalg.norm(X[:, None] - X[None], axis=2)) ** 2; np.fill_diagonal(G, Q2); w = np.linalg.eigvalsh(G); k = B[0]; s = 1 - (2 * Q2) ** .5
    print('%-8s N=%d kernel %.1e, next eigenvalue %.4f, R/sigma %.6f < 0.707107' % (name, len(X), abs(w[:k]).max(), w[k], B[2] / s)); assert abs(w[:k]).max() < 1e-13 and w[k] > .2 and B[2] < s / 2 ** .5 and len(X) == k + B[1]
