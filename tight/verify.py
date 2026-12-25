#!/usr/bin/env python3
"""Checks certificates for packings that meet the orthoplex bound. For every certificate it prints the theorem

    There are N subspaces U_1, ..., U_N of R^m of dimension n whose orthogonal
    projections P_i satisfy tr(P_i P_j) <= n^2/m for all i != j

with the numbers m, n, N of the certificate. If the last line is THEOREM VERIFIED (exit code 0),
every printed theorem is proved.

The mathematics is in ../orthoplex/README.md, section "From the certificate to an exact solution", and in README.md
next to this file, section "The certificates": groups may contain exact zeros, may be frames, and may be doubled.
This is the program ../orthoplex/verify.py with these additions.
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
# what the folder points must prove, as (m, n, N): the rows marked "certificate" in the README
THEOREMS = [(6, 2, 23), (7, 2, 29), (7, 3, 31), (8, 3, 39), (9, 3, 51), (10, 3, 57), (10, 4, 59), (10, 4, 60), (11, 3, 67), (12, 3, 79), (12, 4, 88), (13, 5, 92)]
PARAMETERS = {'m', 'n', 'N'}                # may be missing in an older certificate, see read_centre
OPTIONAL = PARAMETERS | {'zero_pairs', 'doubles'}       # see read_zero_pairs and class Double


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


def read_components(cert, m, n, count, doubled=0):
    """Component number and 'is the extra member' flag of every subspace, the list of basis members and the frames.
    A frame is a component {'basis': [...], 'frame': true} of m/n - 1 subspaces that will be made exactly orthogonal to
    each other. Its last member, the orthogonal complement of their sum, is not listed in the certificate."""
    components = cert['components']
    need(type(components) is list and len(components) + len(cert.get('doubles', [])) >= 2, 'components: there must be at least two')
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
    need(len(basis) + doubled == (m - 1) * (m + 2) // 2, 'components: the number of basis members must be the dimension of the traceless symmetric matrices')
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


class Double:
    """A doubled group. A and B are h x m matrices with m = 2 h, the u[i] are e x h matrices with n = 2 e, and the w[i] are
    weights, all in units of 10^-digits. Member i is the subspace with P = Z^T Z, where Z consists of the rows of u[i] A
    and of u[i] B. The certificate makes the rows of A and B together orthonormal, the rows of every u[i] orthonormal and
    the sum of all w[i] u[i]^T u[i] equal to I. Then every P is a projection of rank n and the sum of all w[i] P_i is I."""

    def __init__(self, data, m, n, digits):
        need(type(data) is dict and set(data) == {'A', 'B', 'u', 'w'}, 'doubles: each needs exactly A, B, u, w')
        need(m % 2 == 0 and n % 2 == 0 and n <= 4, 'doubles: m must be even and n must be 2 or 4')        # the bounds 57 and 33 below need n <= 4
        self.h, self.e, self.m, self.one = m // 2, n // 2, m, 10**digits
        for name in 'AB':
            need(type(data[name]) is list and len(data[name]) == self.h, 'doubles: wrong number of rows')
            for row in data[name]:
                int_list(row, m, 2 * self.one, 'doubles')
        need(type(data['u']) is list and len(data['u']) >= 2, 'doubles: there must be at least two members')
        for u in data['u']:
            need(type(u) is list and len(u) == self.e, 'doubles: wrong number of rows')
            for row in u:
                int_list(row, self.h, 2 * self.one, 'doubles')
        self.A, self.B, self.u = data['A'], data['B'], data['u']
        self.w = int_list(data['w'], len(self.u), self.one, 'doubles')
        need(min(self.w) > 0, 'doubles: a weight is not positive')
        self.members = [DoubleMember(self, k, n) for k in range(len(self.u))]

    def equations(self):
        """The equations of the group itself: value (an exact Fraction) and gradient {block: vector}, rounded down. The
        blocks are 'A', 'B', 0, 1, ... for the u[i], and 'w'."""
        h, m, one, scale = self.h, self.m, self.one, 10**JDIGITS
        def rows_equation(x, name_x, y, name_y, r, s, width):
            value = Fraction(sum(map(mul, x[r], y[s])), one**2) - (1 if name_x == name_y and r == s else 0)
            gx, gy = [0] * (len(x) * width), [0] * (len(y) * width)
            for c in range(width):
                gx[r * width + c] += y[s][c]
                gy[s * width + c] += x[r][c]
            if name_x == name_y:
                return value, {name_x: [scale * (a + b) // one for a, b in zip(gx, gy)]}
            return value, {name_x: [scale * a // one for a in gx], name_y: [scale * b // one for b in gy]}
        for name, x in (('A', self.A), ('B', self.B)):
            for r in range(h):
                for s in range(r, h):
                    yield rows_equation(x, name, x, name, r, s, m)
        for r in range(h):
            for s in range(h):
                yield rows_equation(self.A, 'A', self.B, 'B', r, s, m)
        for k, u in enumerate(self.u):
            for r in range(self.e):
                for s in range(r, self.e):
                    yield rows_equation(u, k, u, k, r, s, h)
        for r in range(h):
            for s in range(r, h):
                products = [sum(row[r] * row[s] for row in u) for u in self.u]
                gradient = {'w': [scale * x // one**2 for x in products]}
                for k, u in enumerate(self.u):
                    g = [0] * (self.e * h)
                    for a, row in enumerate(u):
                        g[a * h + r] += self.w[k] * row[s]
                        g[a * h + s] += self.w[k] * row[r]
                    gradient[k] = [scale * x // one**2 for x in g]
                yield Fraction(sum(map(mul, self.w, products)), one**3) - (1 if r == s else 0), gradient

    def error(self):
        """An upper bound for the Frobenius norms of A A^T - I, B B^T - I and u u^T - I."""
        return sqrt_up(max(sum(Fraction(sum(map(mul, p, q)) - (self.one**2 if r == s else 0), self.one**2)**2
                               for r, p in enumerate(x) for s, q in enumerate(x)) for x in [self.A, self.B] + self.u))


class DoubleMember:
    """Member k of a doubled group, with P = p / d as in Subspace."""

    def __init__(self, group, k, n):
        self.group, self.k, self.n, self.m = group, k, n, group.m
        z = matmul(group.u[k], group.A) + matmul(group.u[k], group.B)
        self.d = group.one**4
        self.p = matmul([list(c) for c in zip(*z)], z)
        self.flat = [x for row in self.p for x in row]

    def gradient(self, b):
        """The derivatives of tr(P P_b) in the entries of A, B and u[k], rounded down: 2 u^T u A P_b, the same with B, and
        2 u (A P_b A^T + B P_b B^T)."""
        g, scale = self.group, 2 * 10**JDIGITS
        u = g.u[self.k]
        uu = matmul([list(c) for c in zip(*u)], u)
        ap, bp = matmul(g.A, b.p), matmul(g.B, b.p)
        middle = [[x + y for x, y in zip(r, s)] for r, s in
                  zip(matmul(ap, [list(c) for c in zip(*g.A)]), matmul(bp, [list(c) for c in zip(*g.B)]))]
        flat = lambda matrix: [scale * x // (g.one**3 * b.d) for row in matrix for x in row]
        return {'A': flat(matmul(uu, ap)), 'B': flat(matmul(uu, bp)), self.k: flat(matmul(u, middle))}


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

def gradients(space, equations, products, doubles):
    """For every equation the pairs (block of unknowns, derivatives in it). A listed subspace is one block, a doubled group
    has the blocks of `Double.equations`."""
    def part_of(i, j):
        a = space[i]
        if isinstance(a, DoubleMember):
            return [((id(a.group), name), g) for name, g in a.gradient(space[j]).items()]
        return [(i, gradient(a, space[j]))]
    out = [part_of(i, j) + part_of(j, i) for i, j in equations]
    out += [[(i, product_gradient(space[j], r, s)), (j, product_gradient(space[i], s, r))] for i, j, r, s in products]
    for group in doubles:
        out += [[((id(group), name), g) for name, g in gradient.items()] for _, gradient in group.equations()]
    return out


def normal_matrix(rows_of_j):
    """K = J~ J~^T as sparse rows {column: value}, in units of 10^(-2 JDIGITS). Exact."""
    touching = {}
    for k, blocks in enumerate(rows_of_j):
        for block, u in blocks:
            touching.setdefault(block, []).append((k, u))
    rows = [{} for _ in rows_of_j]
    for blocks in touching.values():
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
    need(type(cert.get('doubles', [])) is list, 'doubles: not a list')
    doubles = [Double(data, m, n, digits) for data in cert.get('doubles', [])]
    part, extra, basis, frames = read_components(cert, m, n, count, sum(len(g.members) - 1 for g in doubles))
    total = count + len(frames) + sum(len(g.members) for g in doubles)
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
    # all members of a doubled group except the last are basis members; they get the numbers count, count + 1, ...
    first = count
    for g in doubles:
        equations += [(i, j) for j in range(first, first + len(g.members) - 1) for i in range(first)]
        first += len(g.members) - 1
    own = [e for g in doubles for e in g.equations()]
    size = len(equations) + len(products) + len(own)
    need(len(inside) + len(framed) + len(implied) + sum(j < count for i, j in equations) == len(pairs), 'the pairs are not partitioned')
    say('m = %d, n = %d, N = %d, %d of them listed: %d pairs = %d equations + %d implied zeros + %d inside components + %d in frames; ranks %s = %d' % (
        m, n, total, count, len(pairs), sum(j < count for i, j in equations), len(implied), len(inside), len(framed),
        '+'.join([str(len(c['basis'])) for c in cert['components']] + [str(len(g.members) - 1) for g in doubles]), (m - 1) * (m + 2) // 2))
    if doubles:
        say('%d doubled groups: %d equations for pairs with one of their members, %d for the groups themselves' % (
            len(doubles), sum(j >= count for i, j in equations), len(own)))
    if frames:
        say('%d frames: %d more equations say that the listed members of a frame are orthogonal to each other' % (len(frames), len(products)))

    # the centre, the residual, the right inverse A = J~^T S
    space = [Subspace(y, digits) for y in centre]
    mu = sqrt_up(max(s.gram_error2 for s in space))
    space += [member for g in doubles for member in g.members[:-1]]
    need(mu < 1, 'a spanning set is not nearly orthonormal, its dimension is not certified')
    bound('mu', '<=', mu, '|Y^T Y - I| at the centre, where all %d projections are exact and have rank %d' % (count, n))

    unit = 10**(4 * digits)
    values = [inner(space[i], space[j]) for i, j in equations]
    rest = [sum(map(mul, centre[i][r], centre[j][s])) * 10**(2 * digits) for i, j, r, s in products]      # in units of 1 / unit, exact
    eta = sqrt_up(sum((abs(a) * unit // b + 1)**2 for a, b in values) + sum(x * x for x in rest)
                  + sum((abs(x) * unit)**2 for x, _ in own)) / unit
    bound('eta', '<=', eta, 'residual |F(X0)|')
    need(eta < rho, 'the residual of the equations is not below the claimed radius')

    rows_of_j = gradients(space, equations, products, doubles)
    eps = sqrt_up(sum(len(g) for blocks in rows_of_j for _, g in blocks)) / 10**JDIGITS
    bound('eps', '<=', eps, 'rounding of the Jacobian |J - J~|')
    inverse_digits, full = read_inverse(cert, size)
    scale = 10**(2 * JDIGITS + inverse_digits)
    delta = sqrt_up(Fraction(defect_squared(normal_matrix(rows_of_j), full, scale), scale**2))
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
    if doubles:
        tau = max(g.error() for g in doubles) + reach
        need(tau < Fraction(1, 10**6) and sigma > 1 - Fraction(1, 10**6), 'a doubled group is not nearly orthonormal')
        bound('tau', '<=', tau, 'on the ball |A|, |B|, |u| <= 1 + tau for every doubled group')
        weight = max(Fraction(max(g.w), g.one) for g in doubles) + reach      # a weight moves by at most alpha rho
        need(weight <= 1 + tau, 'a weight of a doubled group may exceed 1 + tau on the ball')
        bound('w', '<=', weight, 'on the ball every weight of a doubled group is <= 1 + tau as well')
        hessian = max(hessian, Fraction(57))
    bound('Hessian', '<=', hessian, 'second derivatives: norm of the Hessian of every equation on the ball')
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
    for g in doubles:
        need(min(g.w) > g.one * reach, 'a weight of a doubled group may vanish')
        gamma = min([gamma] + [-Fraction(*inner(a, b)) - 33 * reach for i, a in enumerate(g.members) for b in g.members[:i]])
    need(gamma > 0, 'an inner product inside a component is not certified negative')
    bound('gamma', '>=', gamma, 'inside the components every inner product is <= -gamma at Z')

    target, dimension = Fraction(n * n, m), (m - 1) * (m + 2) // 2
    say('at Z: tr(P_i P_j) = %s for pairs from different components%s, and less for all others' % (target, ' and for %d pairs inside' % len(zero) if zero else ''))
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
    if not sys.argv[1:] and sorted(proved) != sorted(THEOREMS):
        print('the folder points does not prove every row marked "certificate" in the README')
        good = False
    print('THEOREM VERIFIED' if good else 'FAILED')
    return 0 if good else 1


if __name__ == '__main__':
    sys.exit(main())
