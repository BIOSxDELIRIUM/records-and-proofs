#!/usr/bin/env python3
"""39 planes in R^13 and 42 planes in R^14 that meet the simplex bound: proof that they exist.

  python3 simplex/verify.py

Standard library only. Every decision is made with integers and fractions. The argument is in README.md.
"""
import json
import sys
from fractions import Fraction
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CASES = [(13, 2, 39), (14, 2, 42)]
# m: (order p of the cyclic shift, number h of coordinate blocks, the bound A on ||J^T M||^2)
CONFIG = {13: (13, 1, 4096), 14: (7, 2, 32768)}
B = 1 << 96                         # fixed-point scale of the approximate inverse M
EPS = Fraction(1, 1 << 45)          # e: bound for |I - K M|
RADIUS = Fraction(1, 1 << 42)       # r: radius of the ball in y
L = 1404                            # Lipschitz constant of F' = sqrt(169) * 108


class Invalid(ValueError):
    pass


def check(condition, why):
    if not condition:
        raise Invalid(why)


def target(m, n, N):
    """tr(PQ) of two subspaces at the simplex distance."""
    return n - Fraction(n * (m - n) * N, m * (N - 1))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def inverse_guess(K, scale):
    """Gauss-Jordan in fixed point for the matrix K/scale. Nothing is assumed about its accuracy."""
    size = len(K)
    rows = [[a*B//scale for a in row] + [B*int(i == j) for j in range(size)]
            for i, row in enumerate(K)]
    for i in range(size):
        pivot = rows[i][i]
        check(pivot > 0, "nonpositive pivot")
        v = [a*B//pivot for a in rows[i][i+1:]]
        rows[i][i+1:] = v
        for j, row in enumerate(rows):
            if j != i:
                h = row[i]
                row[i+1:] = [a-((h*b) >> 96) for a, b in zip(row[i+1:], v)]
    return [row[size:] for row in rows]


def certify(F, fd, J, jd, A):
    """F/fd is the value and J/jd the derivative at the centre, both exact."""
    check(len(F) == len(J) <= 169, "system size")
    q = EPS + L*A*RADIUS
    check(q < 1 and A*RADIUS**2 <= 1, "contraction or domain")
    check(Fraction(dot(F, F), fd**2) <= ((1-q)*RADIUS)**2, "residual")
    K = [[dot(u, v) for v in J] for u in J]
    M = inverse_guess(K, jd**2)
    den = jd**2*B
    cols = list(zip(*M))
    err2 = sum((den*int(i == j)-dot(u, v))**2
               for i, u in enumerate(K) for j, v in enumerate(cols))
    check(Fraction(err2, den**2) <= EPS**2, "inverse error")
    budget = A*B - abs(sum(row[i] for i, row in enumerate(M)))
    check(budget >= 0 and sum(dot(row, row) for row in M)*EPS**2 <= budget**2,
          "right inverse norm")


def pair_classes(s, p):
    """One representative (a, b, d) of every orbit of pairs of planes: seed a and translate d of seed b.
    Returns those that are imposed: all of them except (a, a, 1)."""
    reps = [(a, b, d) for a in range(s) for b in range(a, s)
            for d in (range(1, p//2+1) if a == b else range(p))]
    seen = set()
    for a, b, d in reps:
        for i in range(p):
            pair = tuple(sorted((a*p+i, b*p+(d+i) % p)))
            check(pair not in seen, "duplicate pair")
            seen.add(pair)
    check(seen == set(combinations(range(s*p), 2)), "incomplete pair coverage")
    dropped = {(a, a, 1) for a in range(s)}
    check(dropped <= set(reps) and p > 2, "row sum recovery")
    return [t for t in reps if t not in dropped]


def system(X, D, m, p, h, c):
    """Value and derivative of all equations at the point X/D: (F, fd, J, jd)."""
    s = len(X)
    flat = [a for frame in X for row in frame for a in row]
    F, J = [], []
    shifts = [[(i//p)*p+(i+d) % p for i in range(m)] for d in range(p)]
    check(shifts[0] == list(range(m)) and
          all(shifts[d][shifts[1][j]] == shifts[(d+1) % p][j]
              for d in range(p) for j in range(m)), "cyclic action")
    den = c.denominator
    fd = den * D**4

    def bilinear(u, v, pairs, g, factor):
        """Sum of x[u][i] * x[v][j] over the pairs (i, j); adds factor times its gradient to g.
        u and v number the frame rows."""
        total = 0
        for i, j in pairs:
            l, r = u*m+i, v*m+j
            total += flat[l]*flat[r]
            g[l] += factor*flat[r]
            g[r] += factor*flat[l]
        return total

    identity = list(enumerate(range(m)))
    # 1. every frame has orthonormal rows
    for a in range(s):
        check(sum(dot(row, row) for row in X[a]) <= 4*D**2, "frame too large")
        for i, j in [(0, 0), (0, 1), (1, 1)]:
            g = [0]*len(flat)
            v = bilinear(2*a+i, 2*a+j, identity, g, D**2)
            F.append((v-int(i == j)*D**2)*D**2*den)
            J.append(g)
    # 2. the sum of all projections is 6 I. An entry depends only on its two blocks and the lag.
    #    The diagonal entry of the first block follows from the trace.
    for i in range(h):
        for j in range(i, h):
            for d in range(p//2+1 if i == j else p):
                if i == j == d == 0:
                    continue
                indices = [(i*p+k, j*p+(k+d) % p) for k in range(p)]
                g = [0]*len(flat)
                v = sum(bilinear(u, u, indices, g, D**2) for u in range(2*s))
                F.append((v-6*int(i == j and d == 0)*D**2)*D**2*den)
                J.append(g)
    # 3. tr(PQ) = c for the imposed pairs
    for a, b, d in pair_classes(s, p):
        g = [0]*len(flat)
        indices = list(enumerate(shifts[d]))
        v = 0
        for i in range(2):
            for j in range(2):
                w = sum(X[a][i][k]*X[b][j][l] for k, l in indices)
                v += w*w
                bilinear(2*a+i, 2*b+j, indices, g, 2*w)
        F.append(v*den-c.numerator*D**4)
        J.append(g)
    return F, fd, J, D**3


def verify(case, data, c):
    m, n, N = case
    p, h, A = CONFIG[m]
    check(n == 2 and N == 3*m and p*h == m and p % 2 == 1, "action size")
    check(c == target(m, n, N) and n+(N-1)*c == 6*n, "wrong c")
    check(all(type(data[k]) is int and data[k] == t
              for k, t in zip(('m', 'n', 'N', 'bits'), (*case, 60))), "metadata")
    X = data['rows']
    check(len(X) == 3*h and all(len(x) == n and all(len(r) == m and
          all(type(v) is int and abs(v) <= 1 << 60 for v in r) for r in x)
          for x in X), "frame format")
    result = system(X, 1 << 60, m, p, h, c)
    certify(*result, A)
    return len(result[0])


def negative_tests(case, data, c):
    """The check must fail for a moved point and for a wrong value of c."""
    for bad_c in (False, True):
        changed = json.loads(json.dumps(data))
        if not bad_c:
            changed['rows'][0][0][0] += 1 << 50
        try:
            verify(case, changed, c+int(bad_c))
        except Invalid as exc:
            check(str(exc) == ("wrong c" if bad_c else "residual"), "unexpected rejection")
        else:
            raise Invalid("negative test accepted")


def main():
    failed = False
    for case in CASES:
        m, n, N = case
        try:
            data = json.loads((ROOT/'points'/f'cyclic{m}.json').read_text())
            c = target(*case)
            count = verify(case, data, c)
            negative_tests(case, data, c)
            print(f"PASS: {N} planes in R^{m}, tr(PQ) = {c} for all {N*(N-1)//2} pairs, "
                  f"d^2 = {n-c} = the simplex bound ({count} equations, self-tests OK)")
        except Exception as exc:
            failed = True
            print("FAIL", case, str(exc))
    if not failed:
        print('ALL CHECKS PASSED')
    return int(failed)


if __name__ == '__main__':
    sys.exit(main())
