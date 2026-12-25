#!/usr/bin/env python3
"""m^2 subspaces of dimension m/2 in R^m on the orthoplex bound: exact check. Standard library only, no floating point in any decision.

  python3 half/check.py        the 18 matrices for R^6 written out in numbers a + b sqrt(3), then every even m up to 24
  python3 half/check.py 10     one dimension m; also writes orthonormal bases of the m^2 subspaces with 40 decimals to m-(m/2)-(m^2).txt
"""
import sys
from decimal import Decimal, getcontext
from itertools import combinations


def need(ok, why):
    """Not an assert: python -O would remove it."""
    if not ok:
        raise SystemExit('FAILED: ' + why)


# A block is ('R', a) for the rotation or ('F', a) for the reflection [cos, sin; sin, -cos] with angle pi * a / (2 v), a modulo 4 v.
# A matrix is a dictionary (p, q) -> block that says how the plane q is mapped to the plane p.
def family(v):
    out = []
    for s in range(v):
        for k in range(v):
            A, B = {}, {}
            for p in range(v):
                q = (s - p) % v
                t = lambda x: 2 * k * (2 * x - s) % (4 * v)
                A[p, q] = ('F', t(min(p, q)))
                B[p, q] = ('R', t(p)) if p != q else ('F', (t(p) + v) % (4 * v))
            out += [A, B]
    return out


def multiply(X, Y, v):
    """Product of two matrices with one block in every row and column."""
    row = {p: (q, b) for (p, q), b in Y.items()}
    out = {}
    for (p, q), (kind, a) in X.items():
        r, (kind2, b) = row[q]
        out[p, r] = ('R' if kind == kind2 else 'F', (a + b if kind == 'R' else a - b) % (4 * v))
    return out


def transpose(X, v):
    return {(q, p): (kind, -a % (4 * v) if kind == 'R' else a) for (p, q), (kind, a) in X.items()}


def cyclotomic(n, known={}):
    """Coefficients of the n-th cyclotomic polynomial, lowest first."""
    if n not in known:
        f = [-1] + [0] * (n - 1) + [1]
        for d in range(1, n):
            if n % d == 0:
                f = divide(f, cyclotomic(d))[0]
        known[n] = f
    return known[n]


def divide(f, g):
    f, q = f[:], [0] * max(1, len(f) - len(g) + 1)
    for i in range(len(f) - len(g), -1, -1):
        c = q[i] = f[i + len(g) - 1]                    # g is monic
        if c:
            for j, x in enumerate(g):
                f[i + j] -= c * x
    return q, f[:len(g) - 1]


def trace_is_zero(X, v):
    """The trace is the sum of 2 cos(pi a / (2 v)) over the rotations on the diagonal: a sum of 4v-th roots of unity."""
    n = 4 * v
    f = [0] * n
    for (p, q), (kind, a) in X.items():
        if p == q and kind == 'R':
            f[a] += 1
            f[-a % n] += 1
    return not any(divide(f, cyclotomic(n))[1])


def check(v):
    S, one = family(v), {(p, p): ('R', 0) for p in range(v)}
    for X in S:
        need(transpose(X, v) == X and multiply(X, X, v) == one and trace_is_zero(X, v), 'a matrix is not a symmetric involution of trace 0')
    for X, Y in combinations(S, 2):
        need(trace_is_zero(multiply(X, Y, v), v), 'two matrices are not orthogonal')
    m = 2 * v
    need(len(S) == 2 * v * v, 'wrong number of matrices')
    print(f'R^{m}: {len(S)} pairwise orthogonal symmetric involutions of trace 0, so {2 * len(S)} subspaces of dimension {v} '
          f'with d^2 >= {m}/4' + (', as good as possible' if 2 * len(S) > m * (m + 1) // 2 else ''))


def check_r6():
    """The same for R^6 with ordinary matrices. Entries are (a + b sqrt 3) / 2, stored as pairs of integers."""
    cos, sin = {0: (2, 0), 1: (-1, 0), 2: (-1, 0)}, {0: (0, 0), 1: (0, 1), 2: (0, -1)}
    neg = lambda x: (-x[0], -x[1])
    S = []
    for plane in range(3):
        a, b = [p for p in range(3) if p != plane]
        for t in range(3):
            c, s = cos[t], sin[t]
            for own, other in (([[(2, 0), (0, 0)], [(0, 0), (-2, 0)]], [[c, s], [s, neg(c)]]),
                               ([[(0, 0), (2, 0)], [(2, 0), (0, 0)]], [[c, neg(s)], [s, c]])):
                M = [[(0, 0)] * 6 for _ in range(6)]
                for i in range(2):
                    for j in range(2):
                        M[2 * plane + i][2 * plane + j] = own[i][j]
                        M[2 * a + i][2 * b + j] = M[2 * b + j][2 * a + i] = other[i][j]
                S.append(M)

    def entry(X, Y, i, j):
        x = [(X[i][k], Y[k][j]) for k in range(6)]
        return sum(p[0] * q[0] + 3 * p[1] * q[1] for p, q in x), sum(p[0] * q[1] + p[1] * q[0] for p, q in x)

    need(len(S) == 18, 'R^6: wrong number of matrices')
    for X in S:
        need(all(X[i][j] == X[j][i] for i in range(6) for j in range(6)), 'R^6: a matrix is not symmetric')
        need(all(entry(X, X, i, j) == ((4, 0) if i == j else (0, 0)) for i in range(6) for j in range(6)), 'R^6: a square is not I')
        need([sum(X[i][i][c] for i in range(6)) for c in (0, 1)] == [0, 0], 'R^6: a trace is not 0')
    for X, Y in combinations(S, 2):
        need([sum(entry(X, Y, i, i)[c] for i in range(6)) for c in (0, 1)] == [0, 0], 'R^6: two matrices are not orthogonal')
    print(f'R^6, matrices written out: {len(S)} symmetric matrices with S^2 = I, tr S = 0 and tr(S S\') = 0, so {2 * len(S)} subspaces with d^2 >= 3/2')


def write(v):
    """Orthonormal bases as decimals, one basis vector per line and m/2 lines per subspace, as in Henry Cohn's table."""
    getcontext().prec = 60
    pi, last, t, n, d, na, da = Decimal(3), 0, Decimal(3), 1, 0, 0, 24
    while pi != last:                                   # the recipe for pi in the documentation of the module decimal
        last, n, na, d, da = pi, n + na, na + 8, d + da, da + 32
        t = t * n / d
        pi += t

    def cos_sin(a):
        x = pi * a / (2 * v)
        x, c, s, term = x, Decimal(1), Decimal(0), Decimal(1)
        for i in range(1, 200):
            term = term * x / i
            if i % 2:
                s += term if i % 4 == 1 else -term
            else:
                c += term if i % 4 == 0 else -term
        return c, s

    m, name = 2 * v, f'{2 * v}-{v}-{4 * v * v}.txt'
    with open(name, 'w') as f:
        for X in family(v):
            M = [[Decimal(0)] * m for _ in range(m)]
            for (p, q), (kind, a) in X.items():
                c, s = cos_sin(a)
                for i, row in enumerate([[c, -s], [s, c]] if kind == 'R' else [[c, s], [s, -c]]):
                    M[2 * p + i][2 * q:2 * q + 2] = row
            for sign in (1, -1):                        # Gram-Schmidt on the columns of I + S or I - S
                basis = []
                for j in range(m):
                    x = [(i == j) + sign * M[i][j] for i in range(m)]
                    for b in basis:
                        h = sum(x[i] * b[i] for i in range(m))
                        x = [x[i] - h * b[i] for i in range(m)]
                    r = sum(y * y for y in x)
                    if r > Decimal('1e-20'):
                        r = r.sqrt()
                        basis.append([y / r for y in x])
                need(len(basis) == v, 'an eigenspace has the wrong dimension')
                for b in basis:
                    f.write(','.join(f'{y:.40f}' for y in b) + '\n')
    print('coordinates written to', name)


if __name__ == '__main__':
    if len(sys.argv) > 1:
        m = int(sys.argv[1])
        need(m > 0 and m % 2 == 0, 'm must be even')
        check(m // 2)
        write(m // 2)
    else:
        check_r6()
        for v in range(1, 13):
            check(v)
        print('ALL CHECKS PASSED')
