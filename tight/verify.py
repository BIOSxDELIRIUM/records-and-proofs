#!/usr/bin/env python3
"""Checks certificates for packings that meet the orthoplex bound. For every certificate it prints the theorem

    There are N subspaces U_1, ..., U_N of R^m of dimension n whose orthogonal
    projections P_i satisfy tr(P_i P_j) <= n^2/m for all i != j

with the numbers m, n, N of the certificate. If the last line is THEOREM VERIFIED (exit code 0),
every printed theorem is proved.

The mathematics is in ../orthoplex/README.md, section "From the certificate to an exact solution", and in README.md
next to this file, section "The certificates": groups may contain exact zeros, and groups may be frames.
This is the program ../orthoplex/verify.py with these two additions.
Standard library only. Every quantity that enters a decision is a Python integer or a
Fraction, there is no floating point. Usage: python3 verify.py [cert.json ...]
Without arguments all files in the folder points next to this program are checked."""
import glob
import json
import os
import sys
import time
from fractions import Fraction
from math import isqrt
from operator import itemgetter, mul

JDIGITS = 12                                # the Jacobian is rounded down to multiples of 10^-12
DATA = {'centre_digits', 'centre', 'components', 'inverse_digits', 'inverse', 'radius'}
PARAMETERS = {'m', 'n', 'N'}                # may be missing in an older certificate, see read_centre
OPTIONAL = PARAMETERS | {'zero_pairs'}      # pairs inside a component that are made exactly orthogonal as well


class Reject(Exception):
    """The certificate does not prove the theorem."""


def need(condition, reason):
    if condition is not True:
        raise Reject(reason)


# ---------------------------------------------------------------- integers, fractions, printing

def matmul(a, b):
    columns = list(zip(*b))
    return [[sum(map(mul, row, column)) for column in columns] for row in a]


def sqrt_up(x, digits=150):
    """A Fraction that is >= sqrt(x), for x >= 0."""
    x = Fraction(x)
    return Fraction(isqrt(x.numerator * 10**(2 * digits) // x.denominator) + 1, 10**digits)


def show(x, up=True):
    """Four significant digits of x > 0, rounded up (upper bounds) or down (lower bounds)."""
    x = Fraction(x)
    need(x > 0, 'a number to be printed is not positive')
    e = (x.numerator.bit_length() - x.denominator.bit_length()) * 30103 // 100000      # log10(2) = 0.30103
    while x < Fraction(10)**e:
        e -= 1
    while x >= Fraction(10)**(e + 1):
        e += 1
    y = x / Fraction(10)**(e - 3)
    k = -(-y.numerator // y.denominator) if up else y.numerator // y.denominator
    if k == 10000:
        k, e = 1000, e + 1
    return '%d.%03de%+d' % (k // 1000, k % 1000, e)


# ---------------------------------------------------------------- reading the certificate

def load(path):
    def not_an_integer(text):
        raise Reject('the certificate contains a number that is not an integer: ' + text[:40])

    def no_duplicates(items):
        need(len({key for key, _ in items}) == len(items), 'the certificate repeats a key')
        return dict(items)

    with open(path, encoding='ascii') as f:
        cert = json.load(f, parse_float=not_an_integer, parse_constant=not_an_integer, object_pairs_hook=no_duplicates)
    need(type(cert) is dict and DATA <= set(cert) <= DATA | OPTIONAL, 'the certificate must have the keys ' + ', '.join(sorted(DATA | PARAMETERS)))
    return cert


def int_list(x, length, bound, what):
    need(type(x) is list and len(x) == length, what + ': wrong length')
    need(all(type(a) is int and -bound <= a <= bound for a in x), what + ': not integers of the allowed size')
    return x


def read_centre(cert):
    """N blocks of n rows of m integers: the rows, divided by 10^digits, span U_i at the centre. So m, n, N are the
    shape of the centre; if the certificate also states them, the two must agree."""
    digits = int_list([cert['centre_digits']], 1, 200, 'centre_digits')[0]
    need(digits >= 1, 'centre_digits must be positive')
    centre = cert['centre']
    need(type(centre) is list and len(centre) >= 2 and type(centre[0]) is list and len(centre[0]) >= 1
         and type(centre[0][0]) is list, 'centre: not a list of subspaces')
    m, n, count = len(centre[0][0]), len(centre[0]), len(centre)
    for name, value in (('m', m), ('n', n), ('N', count)):
        stated = cert.get(name, value)
        need(type(stated) is int and stated == value, 'the stated %s does not fit the centre' % name)
    need(1 <= n < m, 'the dimension of the subspaces must be between 1 and m - 1')
    for block in centre:
        need(type(block) is list and len(block) == n, 'centre: every subspace needs n spanning rows')
        for row in block:
            int_list(row, m, 2 * 10**digits, 'centre row')
    return m, n, count, digits, centre


def read_components(cert, m, n, count):
    """Component number and 'is the extra member' flag of every subspace, the list of basis members and the frames.
    A frame is a component {'basis': [...], 'frame': true} of m/n - 1 subspaces that will be made exactly orthogonal to
    each other. Its last member, the orthogonal complement of their sum, is not listed in the certificate."""
    components = cert['components']
    need(type(components) is list and len(components) >= 2, 'components: there must be at least two')
    part, extra, basis, frames = {}, {}, [], []
    for a, c in enumerate(components):
        need(type(c) is dict and set(c) in ({'basis', 'extra'}, {'basis', 'frame'}), 'components: each needs exactly basis and extra, or basis and frame')
        need(type(c['basis']) is list and len(c['basis']) >= 1, 'components: basis is not a list')
        if 'frame' in c:
            need(c['frame'] is True and n * (len(c['basis']) + 1) == m, 'components: a frame needs m/n - 1 listed members')
            frames.append(c['basis'])
        for i, flag in [(i, False) for i in c['basis']] + ([] if 'frame' in c else [(c['extra'], True)]):
            need(type(i) is int and 0 <= i < count, 'components: a member is not an index 0..N-1')
            need(i not in part, 'components: a subspace is listed twice')
            part[i], extra[i] = a, flag
            if not flag:
                basis.append(i)
    need(len(part) == count, 'components: a subspace is missing')
    need(len(basis) == (m - 1) * (m + 2) // 2, 'components: the number of basis members must be the dimension of the traceless symmetric matrices')
    return part, extra, basis, frames


def read_zero_pairs(cert, part, frames):
    """Pairs of one component, not a frame, whose inner product the certificate makes exactly 0. The other pairs of the
    component must still connect it, because the proof uses the graph of the strictly negative pairs."""
    zero = cert.get('zero_pairs', [])
    need(type(zero) is list, 'zero_pairs: not a list')
    framed = {i for f in frames for i in f}
    for pair in zero:
        int_list(pair, 2, len(part) - 1, 'zero_pairs')
        need(0 <= pair[0] < pair[1] and part[pair[0]] == part[pair[1]] and pair[0] not in framed, 'zero_pairs: not a pair i < j inside a component')
    zero = [tuple(pair) for pair in zero]
    need(len(set(zero)) == len(zero), 'zero_pairs: a pair is repeated')
    return zero


def connected(members, edges):
    seen, stack = set(), [members[0]]
    while stack:
        i = stack.pop()
        if i not in seen:
            seen.add(i)
            stack += [j for j in members if j not in seen and (min(i, j), max(i, j)) in edges]
    return len(seen) == len(members)


# ---------------------------------------------------------------- exact projections

def adjugate(a):
    """(adj, det) of a square integer matrix by the method of Faddeev and LeVerrier, where all divisions are exact.
    It need not be trusted, because the defining identity a adj = det I is checked."""
    n = len(a)
    b = [[int(r == c) for c in range(n)] for r in range(n)]
    for k in range(1, n + 1):
        ab = matmul(a, b)
        coefficient = -sum(ab[r][r] for r in range(n)) // k
        if k < n:
            b = [[ab[r][c] + (coefficient if r == c else 0) for c in range(n)] for r in range(n)]
    adj, det = [[(-1)**(n - 1) * x for x in row] for row in b], (-1)**n * coefficient
    need(matmul(a, adj) == [[det if r == c else 0 for c in range(n)] for r in range(n)], 'adjugate identity')
    return adj, det


class Subspace:
    """U = row space of y / 10^digits. The projection is P = p / d with an integer matrix p and an integer d > 0,
    I - P = q / d, and M^-1 Y^T = w / d, where Y^T = y / 10^digits and M = Y^T Y."""

    def __init__(self, y, digits):
        self.n, self.m = n, m = len(y), len(y[0])
        one = 10**(2 * digits)
        transposed = [list(column) for column in zip(*y)]
        gram = matmul(y, transposed)
        # square of |M - I| in the Frobenius norm
        self.gram_error2 = Fraction(sum((gram[r][c] - (one if r == c else 0))**2 for r in range(n) for c in range(n)), one**2)
        need(self.gram_error2 < 1, 'a spanning set is not nearly orthonormal, its dimension is not certified')
        adj, self.d = adjugate(gram)
        need(self.d > 0, 'a Gram determinant is not positive')
        ay = matmul(adj, y)
        self.p = p = matmul(transposed, ay)
        self.w = [[10**digits * x for x in row] for row in ay]
        self.q = [[(self.d if r == c else 0) - p[r][c] for c in range(m)] for r in range(m)]
        # P is symmetric, idempotent, has trace n and fixes the n spanning vectors: it is the projection onto U
        need(p == [list(column) for column in zip(*p)], 'projection is not symmetric')
        need(matmul(p, p) == [[self.d * x for x in row] for row in p], 'projection is not idempotent')
        need(sum(p[r][r] for r in range(m)) == n * self.d, 'projection has the wrong rank')
        need(matmul(y, p) == [[self.d * x for x in row] for row in y], 'projection does not fix the subspace')
        self.flat = [x for row in p for x in row]
        self.y, self.digits = y, digits


def inner(a, b):
    """<V_a, V_b> = tr(P_a P_b) - n^2/m as an integer numerator and a positive denominator."""
    dd = a.d * b.d
    return a.m * sum(map(mul, a.flat, b.flat)) - a.n * b.n * dd, a.m * dd


def gradient(a, b):
    """The n m partial derivatives of tr(P_a P_b) in the entries of Y_a: the matrix 2 M^-1 Y^T P_b (I - P_a) at a,
    every entry rounded down to a multiple of 10^-JDIGITS (returned as an integer)."""
    numerator = matmul(matmul(a.w, b.p), a.q)
    denominator = a.d * a.d * b.d
    return [2 * 10**JDIGITS * x // denominator for row in numerator for x in row]


def product_gradient(b, r, s):
    """The derivatives of the entry (r, s) of Y_a^T Y_b in the entries of Y_a, in the order of `gradient` (r counts the
    spanning vectors of U_a): row r is spanning vector s of U_b, the other rows vanish. Rounded down as there."""
    row = [10**JDIGITS * x // 10**b.digits for x in b.y[s]]
    return [x for k in range(b.n) for x in (row if k == r else [0] * b.m)]


# ---------------------------------------------------------------- the linear algebra of the certificate

def normal_matrix(space, equations, products):
    """K = J~ J~^T as sparse rows {column: value}, in units of 10^(-2 JDIGITS). Exact."""
    touching = [[] for _ in space]
    for k, (i, j, r, s) in enumerate(products, len(equations)):
        touching[i].append((k, product_gradient(space[j], r, s)))
        touching[j].append((k, product_gradient(space[i], s, r)))
    for k, (i, j) in enumerate(equations):
        touching[i].append((k, gradient(space[i], space[j])))
        touching[j].append((k, gradient(space[j], space[i])))
    rows = [{} for _ in range(len(equations) + len(products))]
    for blocks in touching:
        for k, u in blocks:
            row = rows[k]
            for l, v in blocks:
                row[l] = row.get(l, 0) + sum(map(mul, u, v))
    return rows


def read_inverse(cert, size):
    """The symmetric matrix S, given by its lower triangle in units of 10^-digits, as full rows."""
    digits = int_list([cert['inverse_digits']], 1, 60, 'inverse_digits')[0]
    need(digits >= 0, 'inverse_digits must not be negative')
    lower = cert['inverse']
    need(type(lower) is list and len(lower) == size, 'inverse: wrong number of rows')
    for k, row in enumerate(lower):
        int_list(row, k + 1, 10**(digits + 9), 'inverse row')
    return digits, [lower[k] + [lower[l][k] for l in range(k + 1, size)] for k in range(size)]


def defect_squared(rows, full, unit):
    """Sum of the squares of the entries of K S - unit * I. Exact."""
    need(all(len(row) >= 2 for row in rows), 'the system falls apart')
    picks = [(itemgetter(*row.keys()), list(row.values())) for row in rows]
    total = 0
    for l, column in enumerate(full):       # S is symmetric: its row l is its column l
        for k, (pick, values) in enumerate(picks):
            x = sum(map(mul, values, pick(column)))
            if k == l:
                x -= unit
            total += x * x
    return total


# ---------------------------------------------------------------- the proof

def verify(path, say=print):
    cert = load(path)
    m, n, count, digits, centre = read_centre(cert)
    part, extra, basis, frames = read_components(cert, m, n, count)
    total = count + len(frames)
    radius, radius_digits = int_list(cert['radius'], 2, 10**60, 'radius')
    need(radius > 0 and 0 <= radius_digits <= 1000, 'the radius must be positive')
    rho = Fraction(radius, 10**radius_digits)

    def bound(name, sign, x, meaning):
        say('%-11s %s %s   %s' % (name, sign, show(x, up=sign != '>='), meaning))

    # the three kinds of pairs
    pairs = [(i, j) for i in range(count) for j in range(i + 1, count)]
    in_frame = {i for f in frames for i in f}
    zero = read_zero_pairs(cert, part, frames)
    inside = [(i, j) for i, j in pairs if part[i] == part[j] and i not in in_frame and (i, j) not in set(zero)]
    for a in set(part.values()):
        members = [i for i in part if part[i] == a and i not in in_frame]
        need(not members or connected(members, set(inside)), 'the negative pairs do not connect a component')
    framed = [(i, j) for i, j in pairs if part[i] == part[j] and i in in_frame]
    products = [(i, j, r, s) for i, j in framed for r in range(n) for s in range(n)]
    implied = [(i, j) for i, j in pairs if part[i] != part[j] and extra[i] and extra[j]]
    equations = [(i, j) for i, j in pairs if part[i] != part[j] and not (extra[i] and extra[j])] + zero
    size = len(equations) + len(products)
    need(len(inside) + len(framed) + len(implied) + len(equations) == len(pairs), 'the pairs are not partitioned')
    say('m = %d, n = %d, N = %d, %d of them listed: %d pairs = %d equations + %d implied zeros + %d inside components + %d in frames; ranks %s = %d' % (
        m, n, total, count, len(pairs), len(equations), len(implied), len(inside), len(framed),
        '+'.join(str(len(c['basis'])) for c in cert['components']), len(basis)))
    if frames:
        say('%d frames: %d more equations say that the listed members of a frame are orthogonal to each other' % (len(frames), len(products)))

    # the centre, the residual, the right inverse A = J~^T S
    space = [Subspace(y, digits) for y in centre]
    mu = sqrt_up(max(s.gram_error2 for s in space))
    need(mu < 1, 'a spanning set is not nearly orthonormal, its dimension is not certified')
    bound('mu', '<=', mu, '|Y^T Y - I| at the centre, where all %d projections are exact and have rank %d' % (count, n))

    unit = 10**(4 * digits)
    values = [inner(space[i], space[j]) for i, j in equations]
    rest = [sum(map(mul, centre[i][r], centre[j][s])) * 10**(2 * digits) for i, j, r, s in products]      # in units of 1 / unit, exact
    eta = sqrt_up(sum((abs(a) * unit // b + 1)**2 for a, b in values) + sum(x * x for x in rest)) / unit
    bound('eta', '<=', eta, 'residual |F(X0)|')
    need(eta < rho, 'the residual of the equations is not below the claimed radius')

    eps = sqrt_up(size * 2 * n * m) / 10**JDIGITS
    bound('eps', '<=', eps, 'rounding of the Jacobian |J - J~|')
    inverse_digits, full = read_inverse(cert, size)
    scale = 10**(2 * JDIGITS + inverse_digits)
    delta = sqrt_up(Fraction(defect_squared(normal_matrix(space, equations, products), full, scale), scale**2))
    bound('delta', '<=', delta, 'defect |I - J~ A|')
    norm_s = sqrt_up(Fraction(sum(x * x for row in full for x in row), 10**(2 * inverse_digits)))
    alpha = sqrt_up(norm_s * (1 + delta))
    bound('alpha', '<=', alpha, 'operator norm of the approximate right inverse A')

    # the ball, the second derivatives on it, the fixed point
    reach = alpha * rho
    bound('rho', ' =', rho, 'claimed radius')
    bound('alpha rho', '<=', reach, 'distance from the centre X0 to the exact solution Z')
    sigma = 1 - mu - reach
    need(sigma > 0, 'the claimed radius is too large: a subspace may degenerate')
    bound('sigma', '>=', sigma, 'least singular value of every Y_i on the ball')
    hessian = 10 / sigma**2
    bound('10/sigma^2', '<=', hessian, 'second derivatives: norm of the Hessian of every equation on the ball')
    lipschitz = hessian * sqrt_up(size)
    bound('L', '<=', lipschitz, "Lipschitz constant of F' on the ball, sqrt(%d) times the line above" % size)
    q = delta + eps * alpha + lipschitz * alpha**2 * rho
    bound('q', '<=', q, 'contraction factor, must be below 1')
    need(q < 1, 'no contraction: the inverse is wrong or the claimed radius is too large')
    bound('eta + q rho', '<=', eta + q * rho, 'must be at most rho; then the %d equations have an exact solution Z' % size)
    need(eta + q * rho <= rho, 'the ball is not mapped into itself: the claimed radius is too small')

    # inside the components; a projection of rank n has norm sqrt(n) and moves by at most sqrt(2) reach / sigma
    kappa = 2 * sqrt_up(2 * n) * reach / sigma
    bound('kappa', '<=', kappa, 'change of any inner product between X0 and Z')
    gamma = min([-Fraction(*inner(space[i], space[j])) for i, j in inside], default=Fraction(1)) - kappa
    need(gamma > 0, 'an inner product inside a component is not certified negative')
    bound('gamma', '>=', gamma, 'inside the components every inner product is <= -gamma at Z')

    target, dimension = Fraction(n * n, m), len(basis)
    say('at Z: tr(P_i P_j) = %s for %d pairs, 0 for %d pairs in frames and < %s for the other %d pairs' % (target, len(equations) + len(implied), len(framed), target, len(inside)))
    say('Proved: there are %d subspaces of dimension %d in R^%d with tr(P_i P_j) <= %s for all i != j.' % (total, n, m, target))
    say('So the orthoplex bound %s for the least squared chordal distance is met for N = %s.' % (
        n - target, ', '.join(str(k) for k in range(dimension + 2, total + 1))))
    return m, n, total


def main():
    paths = sys.argv[1:] or sorted(glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'points', '*.json')))
    good, proved = len(paths) > 0, []
    for path in paths:
        start = time.time()
        print('---- ' + os.path.basename(path))
        try:
            proved.append(verify(path))
            print('time: %d s' % (time.time() - start), flush=True)
        except Exception as e:              # anything unexpected is a failure as well
            print('rejected: %s: %s' % (type(e).__name__, e), flush=True)
            good = False
    print('THEOREM VERIFIED' if good else 'FAILED')
    return 0 if good else 1


if __name__ == '__main__':
    sys.exit(main())
