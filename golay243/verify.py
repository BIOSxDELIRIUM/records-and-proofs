#!/usr/bin/env python3
"""THEOREM.  There are 243 subspaces of dimension 11 of R^22 whose orthogonal projections satisfy tr(P_a P_b) = 241/44 for all a != b.
So all squared chordal distances are 11 - 241/44 = 243/44, the simplex bound n(m-n)/m * N/(N-1): the packing is optimal.

    python3 golay243/verify.py            exact proof of everything that the page leaves to a computer, a second

Standard library only. Every number that enters a decision is an integer or a fraction; floating point only proposes an approximate inverse.

The page (README.md) reduces the theorem to three finite statements, which are checked here.
 (1) CODE.   Eleven vectors d_0, ..., d_10 of F_3^5 such that the 242 vectors +-d_x and +-d_x +-d_y (x < y) are all nonzero vectors, each once.
             (They are the columns of a parity check matrix of the ternary Golay code; the statement says that the code is perfect.)
 (2) MATRIX. K = (Legendre symbol of x - y modulo 11) satisfies K^T = -K, K K^T = 11 I - J, K J = 0.
 (3) FLAT.   There is an even function g on Z/11 with |g(0)|^2 = 2, |g(t)| = 1 for t != 0 and sum_s g(s) conj g(s - t) = 1 for every t != 0.
             Unknowns: w = g(0) and g(t) = g(-t) = x_t + i y_t, t = 1, ..., 5. The equations are w^2 = 2, x_t^2 + y_t^2 = 1 and the five
             autocorrelations, which are real because g is even: eleven quadratic polynomials F with integer coefficients in eleven unknowns.
             EXISTENCE. Let z be the point in the file, J = F'(z), A a rational matrix, |.| Frobenius and Euclidean norms, |F(z)| <= eta,
             |I - J A| <= delta, |A| <= alpha, |F'(u) - F'(v)| <= L |u - v|. If q = delta + L alpha^2 r < 1 and eta + q r <= r, then
             t -> t - F(z + A t) maps the ball |t| <= r into itself and contracts, so F has an exact zero within alpha r of z.
             L: F' is linear, so L is the norm of the array of the second derivatives, computed from the coefficients."""
import json
import os
import sys
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt


def need(ok, why):
    if not ok:
        raise SystemExit('FAILED: ' + why)


def code():
    """d_x = X^x modulo the factor X^5 + X^4 + 2 X^3 + X^2 + 2 of X^11 - 1 over F_3"""
    d, out = (1, 0, 0, 0, 0), []
    for _ in range(11):
        out.append(d)
        top = d[4]
        d = tuple((a - top * b) % 3 for a, b in zip((0,) + d[:4], (2, 0, 1, 2, 1)))
    need(d == (1, 0, 0, 0, 0), 'X^11 is not 1')
    plus = lambda a, b, s=1: tuple((x + s * y) % 3 for x, y in zip(a, b))
    minus = lambda a: tuple(-x % 3 for x in a)
    seen = [v for a in out for v in (a, minus(a))]
    for a, b in combinations(out, 2):
        seen += [plus(a, b), minus(plus(a, b)), plus(a, b, -1), plus(b, a, -1)]
    need(len(seen) == 242 and len(set(seen)) == 242 and (0,) * 5 not in seen, 'the vectors do not cover F_3^5 exactly once')
    return out


def matrix():
    squares = {x * x % 11 for x in range(1, 11)}
    K = [[0 if x == y else 1 if (x - y) % 11 in squares else -1 for y in range(11)] for x in range(11)]
    need(all(K[x][y] == -K[y][x] for x in range(11) for y in range(11)) and all(sum(r) == 0 for r in K), 'K is not skew or a row sum is not 0')
    need(all(sum(a * b for a, b in zip(K[x], K[y])) == (10 if x == y else -1) for x in range(11) for y in range(11)), 'K K^T is not 11 I - J')
    return K


def F(X):
    g = [(X[0], 0)] + [None] * 10
    for t in range(1, 6):
        g[t] = g[11 - t] = (X[t], X[5 + t])
    auto = [sum(g[s][0] * g[s - t][0] + g[s][1] * g[s - t][1] for s in range(11)) - 1 for t in range(1, 6)]      # g[-1] is g[10], and so on
    return [X[0]**2 - 2] + [X[t]**2 + X[5 + t]**2 - 1 for t in range(1, 6)] + auto


def jacobian(X):
    """exact, because every component of F is quadratic"""
    columns = []
    for j in range(11):
        a, b = X[:], X[:]
        a[j] += 1
        b[j] -= 1
        columns.append([(u - v) / 2 for u, v in zip(F(a), F(b))])
    return [list(r) for r in zip(*columns)]


def flat(path):
    with open(path) as f:
        z = [Q(s) for s in json.load(f)['point']]
    need(len(z) == 11, 'the point must have eleven coordinates')
    up = lambda q: Q(isqrt(int(q * 4**120)) + 1, 2**120)                      # a rational number above the square root
    J, n = jacobian(z), 11
    M = [[float(x) for x in J[i]] + [float(i == j) for j in range(n)] for i in range(n)]
    for i in range(n):
        p = max(range(i, n), key=lambda q: abs(M[q][i]))
        M[i], M[p] = M[p], M[i]
        M[i] = [x / M[i][i] for x in M[i]]
        for q in range(n):
            if q != i:
                M[q] = [x - M[q][i] * y for x, y in zip(M[q], M[i])]
    A = [[Q(round(x * 2**50), 2**50) for x in r[n:]] for r in M]
    delta = up(sum(((i == j) - sum(J[i][k] * A[k][j] for k in range(n)))**2 for i in range(n) for j in range(n)))
    alpha, eta = up(sum(x * x for r in A for x in r)), up(sum(x * x for x in F(z)))
    zero = jacobian([Q(0)] * n)
    second = [[[a - b for a, b in zip(r, r0)] for r, r0 in zip(jacobian([Q(int(i == j)) for i in range(n)]), zero)] for j in range(n)]
    L = up(sum(x * x for m in second for r in m for x in r))
    r = 2 * eta
    q = delta + L * alpha**2 * r
    need(q < 1 and eta + q * r <= r, 'no contraction')
    print(f'(3) flat function: |F(z)| <= {float(eta):.1e}, |I - J A| <= {float(delta):.1e}, |A| <= {float(alpha):.2f}, L <= {float(L):.2f}, contraction factor <= {float(q):.1e}')
    print(f'    so an exact solution g exists, at most {float(alpha * r):.1e} from the point in the file')
    return z


if __name__ == '__main__':
    code()
    print('(1) code: +-d_x and +-d_x +-d_y are the 242 nonzero vectors of F_3^5, each once')
    matrix()
    print('(2) matrix: K is skew, K K^T = 11 I - J, K J = 0')
    flat(sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'point.json'))
    need(Q(11) - Q(241, 44) == Q(11 * 11, 22) * Q(243, 242) == Q(243, 44), 'the simplex bound')
    print('243 subspaces of dimension 11 of R^22, every pair at squared chordal distance 243/44, the simplex bound')
    print('THEOREM VERIFIED')
