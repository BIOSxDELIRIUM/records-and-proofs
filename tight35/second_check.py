#!/usr/bin/env python3
"""A second proof that 35 subspaces of dimension 3 of R^9 with tr(P_i P_j) = 16/17 exist. It shares no code with verify35.py and uses
other unknowns (45 instead of 70), other equations (38 instead of 63) and other estimates. From the certificate it takes only the starting
point. Standard library, exact fractions; floating point is used only to name the subspaces and to propose an approximate inverse.

  python3 tight35/second_check.py tight35/cert35.json              the proof, a few seconds
  python3 tight35/second_check.py tight35/cert35.json --write F    also writes coordinates with 40 decimals to the file F, in the layout
                                                                   of Henry Cohn's table: one basis vector of R^9 per line, three per subspace

MODEL. The group G of order 21 permutes ten coordinates: x: i -> i+1 modulo 7, y: i -> 2i modulo 7 and 7 -> 8 -> 9 -> 7.
R^9 is the complement of u = e7 + e8 + e9. Orbit A: 21 images of the span of three orthonormal rows. Orbits B and C: 7 images each of the span
of v, w and (y - y^2) w, where y v = v and (1 + y + y^2) w = 0. Then v, w and (y - y^2) w / sqrt(3) are orthogonal, and the span is mapped to
itself by y. All these linear conditions are solved by the choice of the bases FIX, KER and PERP, so there are 9+9+9 + 3+6 + 3+6 = 45 unknowns.

EQUATIONS. Ten say that the rows are orthonormal (v and w are orthogonal by themselves). Let S be the sum of all 35 projections. S is symmetric, commutes with G and has trace
105, and S u = 0 because the bases FIX, KER and PERP are orthogonal to u.
Such a matrix is a I + b J on the first seven coordinates, a circulant (c on the diagonal, d beside it) on the last three and constant between
them; S u = 0 makes this constant 0 and d = -c/2. So the two equations S[0][1] = 0 and S[7][7] = 70/9 give a = 35/3, that is, S = 35/3 on R^9.
Then for every i the sum of tr(P_i P_j) over j != i is 35 - 3 = 34 * 16/17. Hence it is enough to ask for tr(P_i P_j) = 16/17 in all classes of
pairs under G except one class inside each orbit: 26 of the 29 classes.

EXISTENCE. Let z0 be the centre, J = F'(z0) and A a rational matrix close to a right inverse of J. If |F(z0)| <= eta, |I - J A| <= delta, |A| <= alpha,
|F''| <= L on the ball of radius 1/16 around z0 and q = delta + L alpha^2 r, then g(t) = t - F(z0 + A t) satisfies |g'| <= q on |t| <= r. If q < 1,
eta + q r <= r and alpha r <= 1/16, then g maps the ball |t| <= r into itself, and its fixed point is an exact solution. F is a polynomial of
degree at most 4 on every line, so the five-point formula gives J exactly.
Bound L: 3 P = R^T R, where R has the rows r times the square root of their weight (3, 3, 3 or 3, 3, 1). R is linear in z. If b2 is the largest sum of
squares in a basis FIX, KER or PERP, then |R'|^2 <= 6 b2, because |(y - y^2) w|^2 = 3 |w|^2. So |3P| <= |R|^2, |(3P)'| <= 2 |R| |R'|, |(3P)''| <= 2 |R'|^2."""
import json, sys
from decimal import Decimal, getcontext
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt


def need(ok, why):
    if not ok:
        raise SystemExit('FAILED: ' + why)


X, Y = tuple((i + 1) % 7 for i in range(7)) + (7, 8, 9), tuple(2 * i % 7 for i in range(7)) + (8, 9, 7)
R10 = range(10)
dot = lambda a, b: sum(p * q for p, q in zip(a, b))


def compose(p, q):
    return tuple(p[q[i]] for i in R10)


def act(p, v):
    out = [0] * 10
    for i in R10:
        out[p[i]] = v[i]
    return out


G = {tuple(R10)}
while True:
    size = len(G)
    G |= {compose(s, g) for s in (X, Y) for g in list(G)}
    if len(G) == size:
        break
G = sorted(G)
unit = lambda *c: [dict(c).get(i, 0) for i in R10]
FIX = [unit((0, 1)), unit((1, 1), (2, 1), (4, 1)), unit((3, 1), (5, 1), (6, 1))]
PERP = [unit((i, 1)) for i in range(7)] + [unit((7, 1), (8, -1)), unit((8, 1), (9, -1))]
KER = [unit((a, 1), (b, -1)) for c in ((1, 2, 4), (3, 6, 5), (7, 8, 9)) for a, b in ((c[0], c[1]), (c[1], c[2]))]
BASES = [PERP, PERP, PERP, FIX, KER, FIX, KER]
NV = sum(map(len, BASES))
twist = lambda w: [a - b for a, b in zip(act(Y, w), act(Y, act(Y, w)))]
need(len(G) == 21 and NV == 45 and all(sum(v[7:]) == 0 for b in BASES for v in b) and all(act(Y, v) == v for v in FIX)
     and all(not any(map(sum, zip(w, act(Y, w), act(Y, act(Y, w))))) for w in KER), 'the model')


def vectors(z):
    out, k = [], 0
    for b in BASES:
        out.append([sum(z[k + j] * b[j][i] for j in range(len(b))) for i in R10])
        k += len(b)
    return out


def rows(v):
    """orbit -> (weight, row); 3 P is the sum of weight * row^T row"""
    return {'A': [(3, v[0]), (3, v[1]), (3, v[2])], 'B': [(3, v[3]), (3, v[4]), (1, twist(v[4]))], 'C': [(3, v[5]), (3, v[6]), (1, twist(v[6]))]}


def three_p(rs):
    return [[sum(k * r[i] * r[j] for k, r in rs) for j in R10] for i in R10]


def move(p, M):
    inv = [0] * 10
    for i in R10:
        inv[p[i]] = i
    return [[M[inv[i]][inv[j]] for j in R10] for i in R10]


def list_subspaces(z):
    """the 35 subspaces as (orbit, g)"""
    P, items, name = {o: three_p(r) for o, r in rows(vectors(z)).items()}, [], {}
    label = lambda o, g: (o,) + tuple(round(float(x), 6) for r in move(g, P[o]) for x in r)
    for o in 'ABC':
        for g in G:
            if label(o, g) not in name:
                name[label(o, g)] = len(items)
                items.append((o, g))
    need([sum(i[0] == o for i in items) for o in 'ABC'] == [21, 7, 7], 'the orbits')
    return items, [[name[label(o, compose(h, g))] for o, g in items] for h in G]


def classes(z):
    items, action = list_subspaces(z)
    left, found = {frozenset(c) for c in combinations(range(35), 2)}, []
    while left:
        q = min(left, key=sorted)
        orbit = {frozenset(p[i] for i in q) for p in action}
        need(orbit <= left, 'the classes of pairs')
        left -= orbit
        found.append(orbit)
    first, out, skipped = {o: next(i for i, it in enumerate(items) if it[0] == o) for o in 'ABC'}, [], set()
    for orbit in found:
        o = min(items[i][0] for q in orbit for i in q)
        a, b = (items[i] for i in next(sorted(q, key=lambda i: i != first[o]) for q in orbit if first[o] in q))
        if a[0] == b[0] and a[0] not in skipped:
            skipped.add(a[0])                                    # follows from the sum over a row, see EQUATIONS
        else:
            out.append((a[0], b[0], b[1]))
    need(len(found) == 29 and len(out) == 26 and skipped == set('ABC'), 'the classes of pairs')
    return out


def equations(z, cls):
    v = vectors(z)
    P = {o: three_p(r) for o, r in rows(v).items()}
    F = [dot(v[i], v[j]) - (i == j) for i, j in ((0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6))]
    for i, j, value in ((0, 1, 0), (7, 7, Q(70, 9))):
        F.append(sum(move(g, P[o])[i][j] * Q(1, 3 if o == 'A' else 9) for o in 'ABC' for g in G) - value)
    for a, b, g in cls:
        F.append(sum(map(dot, P[a], move(g, P[b]))) * Q(1, 9) - Q(16, 17))
    return F


def start(path):
    """the point of the certificate in the coordinates of this program, by least squares"""
    with open(path) as f:
        d = json.load(f)
    raw = [Q(x, 2**d['bits']) for x in d['z']]
    z = []
    for b, v in zip(BASES, (raw[10 * k:10 * k + 10] for k in range(7))):
        n = len(b)
        M = [[Q(dot(b[i], b[j])) for j in range(n)] + [dot(b[i], v)] for i in range(n)]
        for i in range(n):
            p = next(r for r in range(i, n) if M[r][i])
            M[i], M[p] = M[p], M[i]
            M[i] = [x / M[i][i] for x in M[i]]
            for r in range(n):
                if r != i:
                    M[r] = [x - M[r][i] * y for x, y in zip(M[r], M[i])]
        z += [Q(round(r[n] * 2**70), 2**70) for r in M]
    return z


def prove(path):
    up = lambda q: Q(isqrt(int(q * 4**80)) + 1, 2**80)           # a rational number above the square root
    z = start(path)
    cls = classes(z)
    F0 = equations(z, cls)
    m = len(F0)

    def at(k, t):
        y = z[:]
        y[k] += t
        return equations(y, cls)

    columns = []
    for k in range(NV):
        p1, m1, p2, m2 = at(k, 1), at(k, -1), at(k, 2), at(k, -2)
        columns.append([(8 * (p1[i] - m1[i]) - (p2[i] - m2[i])) / 12 for i in range(m)])
    J = [list(r) for r in zip(*columns)]
    Jf = [[float(x) for x in r] for r in J]
    g = [[dot(p, q) for q in Jf] + [float(i == j) for j in range(m)] for i, p in enumerate(Jf)]
    for i in range(m):
        p = max(range(i, m), key=lambda r: abs(g[r][i]))
        g[i], g[p] = g[p], g[i]
        g[i] = [x / g[i][i] for x in g[i]]
        for r in range(m):
            if r != i:
                g[r] = [x - g[r][i] * y for x, y in zip(g[r], g[i])]
    inverse = [r[m:] for r in g]
    A = [[Q(round(sum(Jf[i][k] * inverse[i][j] for i in range(m)) * 2**50), 2**50) for j in range(m)] for k in range(NV)]
    At = list(zip(*A))
    delta = up(sum(((i == j) - dot(J[i], At[j]))**2 for i in range(m) for j in range(m)))
    alpha, eta = up(sum(x * x for r in A for x in r)), up(sum(x * x for x in F0))
    b2, ball = max(sum(x * x for r in b for x in r) for b in BASES), Q(1, 16)
    size = up(max(sum(k * dot(r, r) for k, r in rs) for rs in rows(vectors(z)).values())) + up(Q(6 * b2)) * ball     # |R| on the ball
    p0, d1, d2 = size**2, 2 * size * up(Q(6 * b2)), Q(12 * b2)
    L = up(Q(m)) * max((2 * p0 * d2 + 2 * d1 * d1) / 9, 21 * d2, Q(2 * b2))                     # pairs, entries of S, lengths
    r = 2 * eta + Q(1, 2**60)
    q = delta + L * alpha**2 * r
    print(f'{NV} unknowns, {m} equations; |F(z0)| <= {float(eta):.2e}, |I - J A| <= {float(delta):.2e}, |A| <= {float(alpha):.3g}, |F\'\'| <= {float(L):.3g}, q <= {float(q):.2e}')
    need(q < 1 and eta + q * r <= r and alpha * r <= ball, 'the contraction')
    print(f'35 subspaces of dimension 3 of R^9 with tr(P_i P_j) = 16/17 exist, at most {float(alpha * r):.1e} from the centre: d^2 = 35/17, the simplex bound')
    return z, cls, A


def write(z, cls, A, path):
    for _ in range(12):                                          # every step gains about ten digits
        F = equations(z, cls)
        z = [Q(round((a - dot(row, F)) * 2**260), 2**260) for a, row in zip(z, A)]
    getcontext().prec = 70
    dec = lambda q: Decimal(q.numerator) / Decimal(q.denominator)
    r2, r3, r6 = (Decimal(k).sqrt() for k in (2, 3, 6))
    lines, bases = [], []
    for o, g in list_subspaces(z)[0]:
        basis = []
        for k, r in rows(vectors(z))[o]:
            t = [dec(Q(x)) / (1 if k == 3 else r3) for x in act(g, r)]
            basis.append(t[:7] + [(t[7] - t[8]) / r2, (t[7] + t[8] - 2 * t[9]) / r6])
        bases.append(basis)
        lines += [','.join(f'{x:.40f}' for x in b) for b in basis]
    worst = max(abs(sum(dot(a, b)**2 for a in p for b in q) - Decimal(16) / 17) for p, q in combinations(bases, 2))
    need(worst < Decimal('1e-45'), 'the coordinates')
    with open(path, 'w') as f:
        f.write('\n'.join(lines) + '\n')
    print(f'coordinates written; every tr(P_i P_j) differs from 16/17 by less than {worst:.0e}')


if __name__ == '__main__':
    need(len(sys.argv) in (2, 4) and (len(sys.argv) == 2 or sys.argv[2] == '--write'), 'usage: second_check.py cert35.json [--write FILE]')
    result = prove(sys.argv[1])
    if len(sys.argv) == 4:
        write(*result, sys.argv[3])
    print('THEOREM VERIFIED')
