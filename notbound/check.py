#!/usr/bin/env python3
"""Exact checker: around eight recorded configurations NO choice of N subspaces reaches the simplex bound: the two that
Cohn's table lists for (m, n, N) = (8,4,31) and (11,2,33), and six packings of this repository.  Python standard library
only, no floating point in any decision.

Theorem checked for every certificate (names as in README.md).  Let c = n(nN - m) / (m(N - 1)).  For every choice
of N n-dimensional subspaces of R^m within geodesic distance R of the certificate's centre,

        max over i < j of  tr(P_i P_j)  >=  c + lower        with lower > 0,

so their smallest squared chordal distance is at most (simplex bound) - lower.  The recorded coordinates lie inside
that ball.  Usage: python3 check.py            (all certificates, with tamper tests)"""
import json
import os
import sys
from fractions import Fraction
from math import gcd, isqrt

HERE = os.path.dirname(os.path.abspath(__file__))
K = 200                                   # projections are rounded to multiples of 2^-K
ONE = 1 << K
CASES = {(8, 4, 31): 'table-8-4-31.txt', (11, 2, 33): 'table-11-2-33.txt',           # the files with the recorded coordinates
         (7, 2, 18): 'packing-7-2-18.txt', (8, 3, 29): 'packing-8-3-29.txt', (11, 3, 46): 'packing-11-3-46.txt',
         (12, 2, 35): '../tight63/better/12-2-35.txt', (14, 2, 43): '../tight63/better/14-2-43.txt',
         (15, 2, 46): '../tight63/better/15-2-46.txt'}


class Reject(Exception):
    pass


def need(condition, why):
    if condition is not True:
        raise Reject(why)


def sqrt_up(x):
    """a Fraction >= sqrt(x)"""
    x = Fraction(x)
    need(x >= 0, 'square root of a negative number')
    s = 1 << 400
    return Fraction(isqrt(x.numerator * s * s // x.denominator) + 1, s)


def matmul(a, b):
    columns = list(zip(*b))
    return [[sum(x * y for x, y in zip(row, column)) for column in columns] for row in a]


def adjugate(a):
    """(adj, det) of an integer matrix (Faddeev-LeVerrier, all divisions exact), checked by a adj = det I."""
    n = len(a)
    b = [[int(r == c) for c in range(n)] for r in range(n)]
    for k in range(1, n + 1):
        ab = matmul(a, b)
        coefficient = -sum(ab[r][r] for r in range(n)) // k
        if k < n:
            b = [[ab[r][c] + (coefficient if r == c else 0) for c in range(n)] for r in range(n)]
    adj = [[(-1) ** (n - 1) * x for x in row] for row in b]
    det = (-1) ** n * coefficient
    need(matmul(a, adj) == [[det if r == c else 0 for c in range(n)] for r in range(n)], 'adjugate identity')
    return adj, det


def projection(y):
    """y: n integer rows of length m spanning U.  Returns ONE * (projection onto U), each entry rounded down:
    P = y^T (y y^T)^-1 y."""
    gram = matmul(y, [list(col) for col in zip(*y)])
    adj, det = adjugate(gram)
    need(det > 0, 'the rows are linearly dependent')
    yt = [list(col) for col in zip(*y)]
    num = matmul(matmul(yt, adj), y)
    return [[(ONE * x) // det for x in row] for row in num]


def dot(a, b):
    return sum(x * y for ra, rb in zip(a, b) for x, y in zip(ra, rb))


def fro2(a):
    return sum(x * x for row in a for x in row)


def read_table(path, m, n, N):
    """the published decimal coordinates: one vector per line, n lines per subspace; exact rational values."""
    rows = [[Fraction(t) for t in line.split(',')] for line in open(path, encoding='ascii') if line.strip()]
    need(len(rows) == n * N and all(len(r) == m for r in rows), 'table file has the wrong shape')
    scale = 1
    for r in rows:
        for x in r:
            scale = scale * x.denominator // gcd(scale, x.denominator)
    ints = [[int(x * scale) for x in r] for r in rows]
    return [ints[n * i:n * (i + 1)] for i in range(N)]


def check(cert, table_path, say=print):
    m, n, N, bits = (cert[k] for k in ('m', 'n', 'N', 'bits'))
    need((m, n, N) in CASES and type(bits) is int, 'unexpected case')
    E = N * (N - 1) // 2
    c = Fraction(n * (n * N - m), m * (N - 1))
    frames = cert['centre']
    need(len(frames) == N and all(len(y) == n and all(len(r) == m and all(type(v) is int and abs(v) <= 1 << (bits + 1)
                                                                    for v in r) for r in y) for y in frames), 'centre')
    pairs = [(i, j) for i in range(N) for j in range(i + 1, N)]
    weights, wbits = cert['weights'], cert['weight_bits']
    need(len(weights) == E and all(type(w) is int and w >= 0 for w in weights) and sum(weights) == 1 << wbits,
         'weights must be non-negative integers with sum 2^weight_bits')
    say('(m, n, N) = (%d, %d, %d):  the simplex bound asks tr(P_i P_j) = c = %s for all %d pairs' % (m, n, N, c, E))

    # the centre
    P = [projection(y) for y in frames]
    e = Fraction(1, ONE)                                   # error of every entry of every rounded projection
    tr_err = 3 * m * m * e                                 # error of tr(P_i P_j)
    f = [Fraction(dot(P[i], P[j]), ONE * ONE) - c for i, j in pairs]
    f_max_up = max(f) + tr_err
    lam_den = 1 << wbits
    phi_low = sum(w * x for w, x in zip(weights, f)) / lam_den - tr_err
    need(phi_low > 0, 'the weighted average of tr(P_i P_j) - c is not positive at the centre')

    S = [[sum(p[a][b] for p in P) for b in range(m)] for a in range(m)]
    S_frac = [[Fraction(S[a][b], ONE) - (Fraction(N * n, m) if a == b else 0) for b in range(m)] for a in range(m)]
    S0 = sqrt_up(fro2(S_frac)) + N * m * e                 # |sum P_i - (Nn/m) I| at the centre

    lam = [[0] * N for _ in range(N)]                      # weights as a symmetric matrix, units 2^-wbits
    for (i, j), w in zip(pairs, weights):
        lam[i][j] = lam[j][i] = w

    # first derivative: |G_i| with G_i = (I - P_i) H_i P_i and H_i = sum_j lambda_ij P_j
    g2 = 0
    for i in range(N):
        H = [[sum(lam[i][j] * P[j][a][b] for j in range(N) if j != i) for b in range(m)] for a in range(m)]
        Q = [[(ONE if a == b else 0) - P[i][a][b] for b in range(m)] for a in range(m)]
        G = matmul(matmul(Q, H), P[i])                     # units 2^-(wbits + 3K)
        G_up = sqrt_up(Fraction(fro2(G), (lam_den * ONE ** 3) ** 2)) + 4 * m * e
        g2 += G_up * G_up
    grad = 2 * sqrt_up(g2)

    # second derivative: mu_ij = lambda_ij - 1/E = M_ij / (E 2^wbits)
    den = E * lam_den
    M = [[(lam[i][j] * E - lam_den) if i != j else 0 for j in range(N)] for i in range(N)]
    rho = max(Fraction(sum(abs(x) for x in row), den) for row in M)
    a0_up = Fraction(0)
    for i in range(N):
        A = [[sum(M[i][j] * P[j][a][b] for j in range(N)) for b in range(m)] for a in range(m)]
        t = sum(A[a][a] for a in range(m))
        A0 = [[m * A[a][b] - (t if a == b else 0) for b in range(m)] for a in range(m)]     # units 1/(m den 2^K)
        a0 = sqrt_up(Fraction(fro2(A0), (m * den * ONE) ** 2)) + 2 * rho * m * e
        a0_up = max(a0_up, a0)
    sqrt2 = sqrt_up(2)

    # the recorded coordinates: inside the ball, and how close they come to the bound
    T = [projection(y) for y in read_table(table_path, m, n, N)]
    dist2 = Fraction(0)
    for p, t in zip(P, T):
        diff = sqrt_up(Fraction(fro2([[x - y for x, y in zip(rp, rt)] for rp, rt in zip(p, t)]), ONE * ONE)) + 2 * m * e
        s = diff * diff / 2                                # >= sum of sin^2 of the principal angles
        need(s < Fraction(1, 2), 'a recorded subspace is far from the centre')
        dist2 += s / (1 - s)                               # >= sum of theta^2
    dist = sqrt_up(dist2)
    ft = [Fraction(dot(T[i], T[j]), ONE * ONE) - c for i, j in pairs]
    say('  recorded coordinates: max tr(P_i P_j) - c = %.6e  (their smallest d^2 is the bound minus this)' % float(max(ft)))
    say('  recorded coordinates are within distance %.3e of the centre' % float(dist))
    say('  centre: max tr(P_i P_j) - c <= %.6e' % float(f_max_up))

    results = []
    need(len(cert['radii']) > 0, 'the certificate names no radius, so nothing is proved')
    for num, exp in cert['radii']:
        R = Fraction(num, 10 ** exp)
        need(dist < R, 'the recorded coordinates are not inside the ball')
        kappa = 2 * sqrt2 * (S0 + sqrt_up(2 * N) * R) / E + 2 * sqrt2 * a0_up + 2 * rho * (1 + 2 * R)
        lower = phi_low - grad * R - kappa * R * R / 2
        need(lower > 0, 'no conclusion at radius %d e-%d' % (num, exp))
        say('  PROVED: every configuration within distance %d e-%d has max tr(P_i P_j) - c >= %.6e > 0'
            % (num, exp, float(lower)))
        results.append((R, lower))
    return results


def tamper_tests(cert, table_path):
    """the checker must reject: a ball too large, weights that do not sum to 1, a moved centre."""
    quiet = lambda *a: None
    # the centre moves by 2^-12; a ball of radius 1/100 is wider than that and a centre moved so little still proves the statement,
    # so there it moves by 2^-6, out of the ball
    shift = 6 if max(Fraction(num, 10 ** exp) for num, exp in cert['radii']) >= Fraction(1, 100) else 12
    bad = [('huge radius', dict(cert, radii=[[1, 1]])),
           ('weights', dict(cert, weights=[cert['weights'][0] + 1] + cert['weights'][1:])),
           ('moved centre', dict(cert, centre=[[[v + (1 << (cert['bits'] - shift)) if (i, r, k) == (0, 0, 0) else v
                                                  for k, v in enumerate(row)] for r, row in enumerate(y)]
                                                for i, y in enumerate(cert['centre'])]))]
    for name, b in bad:
        try:
            check(b, table_path, quiet)
        except Reject:
            continue
        raise Reject('tamper test accepted: ' + name)


def main():
    ok = True
    for (m, n, N), name in CASES.items():
        case = '%d-%d-%d' % (m, n, N)
        try:
            cert = json.load(open(os.path.join(HERE, 'cert-%s.json' % case), encoding='ascii'))
            need((cert['m'], cert['n'], cert['N']) == (m, n, N), 'the certificate is for another row')
            table = os.path.join(HERE, name)
            check(cert, table)
            tamper_tests(cert, table)
            print('  tamper tests rejected as they should')
        except Exception as exc:
            ok = False
            print('FAIL %s: %s: %s' % (case, type(exc).__name__, exc))
    print('ALL CHECKS PASSED' if ok else 'FAILED')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
