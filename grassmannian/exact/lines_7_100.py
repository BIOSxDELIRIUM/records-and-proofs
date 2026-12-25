#!/usr/bin/env python3
"""100 lines in R^7 whose pairwise |cos| never exceeds 3/5, so squared chordal distance 16/25 = 0.64 (exact arithmetic).

The construction: the 72 roots r of E6, each lifted to (sqrt(4/5) r/|r|, sqrt(1/5)); the 27 lines through the minimal
weights w of E6, put in the hyperplane as (w/|w|, 0); and the pole (0,...,0,1).  E6 is taken inside E8 as the roots
with x6 = x7 = -x8, the weights as the projections of the remaining E8 roots onto that subspace.

  roots x roots     cos = (4/5) cos(r,r') + 1/5   with cos(r,r') in {1/2, 0, -1/2, -1}  ->  3/5, 1/5, -1/5, -3/5
  roots x weights   cos^2 = (4/5) (r.w)^2 / (|r|^2 |w|^2) = (4/5)(3/8) = 3/10 or 0
  weights x weights |cos| = 1/4 or 1/2
  pole              cos^2 = 1/5 with a lifted root, 0 with a weight line

Run: python3 lines_7_100.py [folder]     writes 7-1-97.txt ... 7-1-100.txt (32 digits) if a folder is given."""
import itertools, sys
from decimal import Decimal, getcontext
from fractions import Fraction as F

if not __debug__:
    raise SystemExit('run this without -O: its checks are assert statements')
h = F(1, 2)
E8 = []
for i, j in itertools.combinations(range(8), 2):
    for a, b in itertools.product((1, -1), repeat=2):
        v = [F(0)] * 8; v[i] = F(a); v[j] = F(b); E8.append(tuple(v))
E8 += [tuple(h * s for s in signs) for signs in itertools.product((1, -1), repeat=8) if signs.count(-1) % 2 == 0]
assert len(E8) == 240
dot = lambda x, y: sum(a * b for a, b in zip(x, y))
roots = [r for r in E8 if r[5] == r[6] == -r[7]]
def project(x):
    t = (x[5] + x[6] - x[7]) / 3
    return x[:5] + (t, t, -t)
weights = []
for x in E8:
    w = project(x)
    if dot(w, w) == F(4, 3) and w not in weights and tuple(-a for a in w) not in weights: weights.append(w)
assert len(roots) == 72 and len(weights) == 27 and all(dot(r, r) == 2 for r in roots)
# exact squared cosines of all pairs
cos2 = []
for r, s in itertools.combinations(roots, 2): cos2.append((F(4, 5) * dot(r, s) / 2 + F(1, 5)) ** 2)
for r in roots:
    cos2 += [F(4, 5) * dot(r, w) ** 2 / (2 * F(4, 3)) for w in weights] + [F(1, 5)]
for u, w in itertools.combinations(weights, 2): cos2.append(dot(u, w) ** 2 / F(16, 9))
cos2 += [F(0)] * len(weights)
assert len(cos2) == 100 * 99 // 2 and max(cos2) == F(9, 25)
print("exact check passed: 100 lines in R^7, largest squared cosine 9/25, squared chordal distance 16/25 = 0.64")
if len(sys.argv) > 1:
    getcontext().prec = 40
    D = lambda q: Decimal(q.numerator) / Decimal(q.denominator)
    # orthonormal basis of the 6-space x6 = x7 = -x8
    basis = [[Decimal(int(i == k)) for i in range(8)] for k in range(5)]
    t = 1 / Decimal(3).sqrt(); basis.append([Decimal(0)] * 5 + [t, t, -t])
    coords = lambda v: [sum(D(a) * e for a, e in zip(v, b)) for b in basis]
    a, b, r2, w2 = (Decimal(4) / 5).sqrt(), (Decimal(1) / 5).sqrt(), Decimal(2).sqrt(), (Decimal(4) / 3).sqrt()
    core = [[a * c / r2 for c in coords(r)] + [b] for r in roots]
    holes = [[c / w2 for c in coords(w)] + [Decimal(0)] for w in weights]
    pole = [[Decimal(0)] * 6 + [Decimal(1)]]
    lines = core + holes + pole
    for N in (97, 98, 99, 100):
        with open(f"{sys.argv[1]}/7-1-{N}.txt", "w") as f:
            for v in lines[:N]: f.write(",".join(f"{+x:.32f}" for x in v) + "\n")
        print("wrote", f"7-1-{N}.txt")
