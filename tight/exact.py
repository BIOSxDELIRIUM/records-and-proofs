#!/usr/bin/env python3
"""Two packings with exact coordinates: 17 planes in R^5 and 44 planes in R^8 on the orthoplex bound. Standard library only.
Numbers a + b sqrt(3) with rational a, b are stored as pairs of fractions, so nothing is rounded."""
import json
import os
from fractions import Fraction as F
from itertools import combinations, product

HERE = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'exact')
ZERO, ONE = (F(0), F(0)), (F(1), F(0))


def need(ok, why):
    """Not an assert: python -O would remove it."""
    if not ok:
        raise SystemExit('FAILED: ' + why)


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def times(x, y):
    return x[0] * y[0] + 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0]


def matmul(A, B):
    columns = [[(k, x) for k, x in enumerate(c) if x != ZERO] for c in zip(*B)]
    out = []
    for row in A:
        line = []
        for c in columns:
            s = ZERO
            for k, x in c:
                if row[k] != ZERO:
                    s = add(s, times(row[k], x))
            line.append(s)
        out.append(line)
    return out


def trace_of_product(A, B):
    s = ZERO
    for i, row in enumerate(A):
        for k, x in enumerate(row):
            if x != ZERO and B[k][i] != ZERO:
                s = add(s, times(x, B[k][i]))
    return s


def check(P, m, n, count):
    """There are `count` matrices, every one is the projection onto a subspace of dimension n of R^m, and all pairs have tr(P Q) <= n^2/m < n,
    so the subspaces are different."""
    need(len(P) == count, f'{len(P)} matrices, not {count}')
    for A in P:
        need(len(A) == m and all(len(r) == m for r in A), 'a matrix has the wrong size')
        need(A == [list(c) for c in zip(*A)] and matmul(A, A) == A, 'a matrix is not a projection')
        need(trace_of_product(A, A) == (n, 0), 'a projection has the wrong rank')
    values = {}
    for A, B in combinations(P, 2):
        a, b = trace_of_product(A, B)
        need(b == 0 and a <= F(n * n, m), 'two subspaces are too close')
        values[a] = values.get(a, 0) + 1
    print(f'{len(P)} subspaces of dimension {n} in R^{m}: exact projections, tr(P Q) takes the values '
          + ', '.join(f'{a} ({k} pairs)' for a, k in sorted(values.items())) + f'; the bound is {F(n * n, m)}')
    print(f'So the orthoplex bound {n - F(n * n, m)} is met for N = {(m - 1) * (m + 2) // 2 + 2}, ..., {len(P)}.')


def planes_r5():
    def number(text):
        return (F(0), F(text[:-6])) if text.endswith('*sqrt3') else (F(text), F(0))
    with open(os.path.join(HERE, '5-2-17.json')) as f:
        return [[[number(x) for x in row] for row in A] for A in json.load(f)]


def planes_r8():
    """Blocks of symmetric Pauli matrices. A frame {a, b} gives the planes (I +- a)(I +- b)/4, a block {c, a, b} the planes
    (I +- c)(I + cos t a + sin t b)/4 with t = 0, 120, 240 degrees."""
    small = {'I': [[1, 0], [0, 1]], 'X': [[0, 1], [1, 0]], 'Z': [[1, 0], [0, -1]], 'Y': [[0, -1], [1, 0]]}

    def pauli(word):
        return [[(F(small[word[0]][i >> 2][j >> 2] * small[word[1]][i >> 1 & 1][j >> 1 & 1] * small[word[2]][i & 1][j & 1]), F(0))
                 for j in range(8)] for i in range(8)]

    def combine(*terms):
        out = [[ONE if i == j else ZERO for j in range(8)] for i in range(8)]
        for x, A in terms:
            out = [[add(p, times(x, q)) for p, q in zip(r, s)] for r, s in zip(out, A)]
        return out

    def quarter(A):
        return [[(x / 4, y / 4) for x, y in row] for row in A]

    with open(os.path.join(HERE, '8-2-44.json')) as f:
        blocks = json.load(f)
    used, P = [], []
    for block in blocks:
        if 'frame' in block:
            a, b = map(pauli, block['frame'])
            for s, t in product((1, -1), repeat=2):
                P.append(quarter(matmul(combine(((F(s), F(0)), a)), combine(((F(t), F(0)), b)))))
        else:
            c, a, b = (pauli(block[k]) for k in 'cab')
            for s in (1, -1):
                for co, si in (((F(1), F(0)), ZERO), ((F(-1, 2), F(0)), (F(0), F(1, 2))), ((F(-1, 2), F(0)), (F(0), F(-1, 2)))):
                    P.append(quarter(matmul(combine(((F(s), F(0)), c)), combine((co, a), (si, b)))))
    return P


if __name__ == '__main__':
    check(planes_r5(), 5, 2, 17)
    check(planes_r8(), 8, 2, 44)
    print('EXACT CHECK PASSED')
