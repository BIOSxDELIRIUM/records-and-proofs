#!/usr/bin/env python3
"""A Hadamard matrix of order m gives (m-1)(m+2) subspaces of dimension m/2 in R^m on the orthoplex bound.
Exact check of the construction in README.md for m divisible by 4. Standard library only, no floating point.

  python3 half/check_hadamard.py          m = 4, 8, 12, 16, 20, 24, 28
  python3 half/check_hadamard.py 44       one m for which hadamard() below has a matrix
"""
import sys
from itertools import combinations
from math import gcd


def check(condition, why):
    if not condition:
        raise SystemExit('FAILED: ' + why)


def is_prime(q):
    return q > 1 and all(q % d for d in range(2, int(q ** 0.5) + 1))


def hadamard(m):
    """Paley's two constructions with a prime, or doubling: enough for the orders used here. Else None."""
    if m <= 2:
        return [[1]] if m == 1 else [[1, 1], [1, -1]]
    q = m - 1
    if q % 4 == 3 and is_prime(q):                                  # Paley I
        chi = [0] + [1 if pow(a, (q - 1) // 2, q) == 1 else -1 for a in range(1, q)]
        return [[1] * m] + [[-1] + [1 if i == j else chi[(j - i) % q] for j in range(q)] for i in range(q)]
    q = m // 2 - 1
    if m % 4 == 0 and q % 4 == 1 and is_prime(q):                   # Paley II
        chi = [0] + [1 if pow(a, (q - 1) // 2, q) == 1 else -1 for a in range(1, q)]
        C = [[0] + [1] * q] + [[1] + [chi[(j - i) % q] for j in range(q)] for i in range(q)]
        same, other = [[1, -1], [-1, -1]], [[1, 1], [1, -1]]
        return [[same[x][y] if i == j else C[i][j] * other[x][y] for j in range(q + 1) for y in range(2)]
                for i in range(q + 1) for x in range(2)]
    H = hadamard(m // 2) if m % 2 == 0 else None                    # doubling
    return H and [r + r for r in H] + [r + [-x for x in r] for r in H]


def family(m, H):
    """The m(m+1)/2 matrices, the identity first. An entry is stored as twice its value: a sum of n-th roots
    of unity {exponent: coefficient}, n = lcm(4, m/4). A matrix is {(i, j): entry}."""
    u = m // 4
    n = 4 * u // gcd(4, u)

    def const(x):
        return {0: 2 * x}

    def cos(a):
        out = {a % n: 1}
        out[-a % n] = out.get(-a % n, 0) + 1
        return out

    def sin(a):
        return cos(a - n // 4)

    def times(e, sign):
        return {k: sign * c for k, c in e.items()}

    def put(X, i, j, e):
        check((i, j) not in X, 'blocks overlap')
        X[i, j] = X[j, i] = e

    def angle(j, k, b):                                             # 2 pi j k / u + b pi / 2
        return (j * k * (n // u) + b * (n // 4)) % n

    def matching(r):                                                # 1-factorisation of K_2u, the circle method
        o = 2 * u - 1
        return [(r, o)] + [((r - h) % o, (r + h) % o) for h in range(1, u)]

    matrices = [{(i, i): const(row[i] * H[0][i]) for i in range(m)} for row in H]     # 1. diagonal
    for r in range(1, 2 * u - 1):                                   # 2. between blocks of four
        for d in (1, -1):
            for b in (0, 1):
                for k in range(u):
                    X = {}
                    for j, (p, q) in enumerate(matching(r)):
                        c, s = cos(angle(j, k, b)), sin(angle(j, k, b))
                        block = [[c, times(s, -d)], [s, times(c, d)]]               # R(t) diag(1, d)
                        for x in range(2):
                            for y in range(2):
                                put(X, 2 * p + x, 2 * q + y, block[x][y])
                    matrices.append(X)
    pairs = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]  # M_0, M_1, M_2
    for r in range(3):                                              # 3. inside blocks of four
        for b in (0, 1):
            for k in range(u):
                X = {}
                for j, (p, q) in enumerate(matching(0)):
                    v = (2 * p, 2 * p + 1, 2 * q, 2 * q + 1)
                    for x, y in pairs[r]:                                           # cos(t) P_r
                        put(X, v[x], v[y], cos(angle(j, k, b)))
                    for sign, (x, y) in zip((1, -1), pairs[(r + 1) % 3]):           # sin(t) Q_(r+1)
                        put(X, v[x], v[y], times(sin(angle(j, k, b)), sign))
                matrices.append(X)
    return n, matrices


def divide(f, g):
    f, q = f[:], [0] * max(1, len(f) - len(g) + 1)
    for i in range(len(f) - len(g), -1, -1):
        c = q[i] = f[i + len(g) - 1]                                # g is monic
        if c:
            for j, x in enumerate(g):
                f[i + j] -= c * x
    return q, f[:len(g) - 1]


def cyclotomic(n, known={}):
    """Coefficients of the n-th cyclotomic polynomial, lowest first."""
    if n not in known:
        f = [-1] + [0] * (n - 1) + [1]
        for d in range(1, n):
            if n % d == 0:
                f = divide(f, cyclotomic(d))[0]
        known[n] = f
    return known[n]


def verify(m):
    check(m >= 4 and m % 4 == 0, 'm must be divisible by 4')
    H = hadamard(m)
    check(H is not None, f'this program builds no Hadamard matrix of order {m}')
    check(all(x in (1, -1) for r in H for x in r) and len(H) == m and
          all(sum(a * b for a, b in zip(H[i], H[j])) == m * (i == j) for i in range(m) for j in range(m)),
          'not a Hadamard matrix')
    n, matrices = family(m, H)
    phi = cyclotomic(n)

    def is_zero(f):
        return not any(divide(f, phi)[1])

    def add(f, x, y):                                               # f += x * y
        for a, s in x.items():
            for b, t in y.items():
                f[(a + b) % n] += s * t

    check(len(matrices) == m * (m + 1) // 2, 'count')
    check(matrices[0] == {(i, i): {0: 2} for i in range(m)}, 'the first matrix is the identity')
    for X in matrices:                                              # symmetric, square = I
        rows = [{} for _ in range(m)]
        for (i, j), e in X.items():
            check(X[j, i] == e, 'symmetry')
            rows[i][j] = e
        for i in range(m):
            for j in range(i, m):
                f = [0] * n
                f[0] = -4 * (i == j)
                for h in rows[i].keys() & rows[j].keys():
                    add(f, rows[i][h], rows[j][h])
                check(is_zero(f), 'square')
    for X, Y in combinations(matrices, 2):                          # orthogonal; with X = I: trace 0
        f = [0] * n
        for ij in X.keys() & Y.keys():
            add(f, X[ij], Y[ij])
        check(is_zero(f), 'orthogonality')
    D = len(matrices) - 1
    print(f'm = {m}: the identity and {D} symmetric orthogonal matrices of trace 0, pairwise orthogonal, so '
          f'{2 * D} = (m-1)(m+2) subspaces of dimension {m // 2} with d^2 >= {m // 4}')


if __name__ == '__main__':
    for m in [int(a) for a in sys.argv[1:]] or [4, 8, 12, 16, 20, 24, 28]:
        verify(m)
    print('ALL CHECKS PASSED')
