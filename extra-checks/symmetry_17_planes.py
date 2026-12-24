"""The 17 planes in R^5: all traces tr(PQ), and the group of order 12, in exact arithmetic over Q(sqrt 3).
The group consists of the permutations that preserve all tr(P_i P_j) and all tr(P_i P_j P_k); it is found by exhaustive search.
Standard library only.   python3 symmetry_17_planes.py"""
from fractions import Fraction as F
from itertools import combinations


def check(condition, why):
    if not condition:
        raise SystemExit('FAILED: ' + why)


# a number a + b sqrt(3) is the pair (a, b)
def times(x, y): return x[0] * y[0] + 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0]
def total(xs):
    xs = list(xs)
    return sum((x[0] for x in xs), F(0)), sum((x[1] for x in xs), F(0))
def inverse(x):
    d = x[0]**2 - 3 * x[1]**2
    return x[0] / d, -x[1] / d
def num(x): return x if isinstance(x, tuple) else (F(x), F(0))
def scale(k, v): return [times(num(k), x) for x in v]
def add(*vs): return [total(c) for c in zip(*vs)]
def dot(x, y): return total(times(a, b) for a, b in zip(x, y))
def matmul(A, B): return [[total(times(a, b) for a, b in zip(r, c)) for c in zip(*B)] for r in A]
def trace(A): return total(A[i][i] for i in range(len(A)))


def projection(x, y):
    a, b, c = dot(x, x), dot(x, y), dot(y, y)
    d = inverse(add([times(a, c)], scale(-1, [times(b, b)]))[0])
    P = [[times(d, total([times(c, times(x[i], x[j])), times(num(-1), times(b, total([times(x[i], y[j]), times(y[i], x[j])]))),
                          times(a, times(y[i], y[j]))])) for j in range(5)] for i in range(5)]
    check(matmul(P, P) == P and P == [list(r) for r in zip(*P)] and trace(P) == num(2), 'not a projection of rank 2')
    return P


h, r = F(1, 2), (F(0), F(1, 2))                                     # 1/2 and sqrt(3)/2
omega = [(num(1), num(0)), (num(-h), r), (num(-h), (F(0), -h))]
eta = [(times(num(-1), y), x) for x, y in omega]                    # omega turned by 90 degrees
def e(i): return [num(int(j == i % 3)) for j in range(3)] + [num(0)] * 2
def plane_vector(v): return [num(0)] * 3 + list(v)
one = add(e(0), e(1), e(2))
even = [(1, 1, 1), (-1, -1, 1), (-1, 1, -1), (1, -1, -1)]
def flip(v, s): return [times(num(s[i]), v[i]) for i in range(3)] + v[3:]

planes = [('a', i, projection(e(i), plane_vector(omega[i]))) for i in range(3)]
planes += [('b', i, projection(add(scale(2, e(i)), scale(s, e(i - 1))), add(e(i + 1), scale(-2 * s, plane_vector(eta[i])))))
           for i in range(3) for s in (1, -1)]
vc = [add(scale(3, e(i)), scale(-1, one), scale(2, plane_vector(eta[i]))) for i in range(3)]
vd = [add(scale(18, e(i)), scale(-6, one), scale((F(0), F(-5)), plane_vector(omega[i])), scale(-3, plane_vector(eta[i]))) for i in range(3)]
check(add(*vc) == add(*vd) == [num(0)] * 5, 'the three vectors do not have sum 0')
planes += [(kind, k, projection(flip(v[0], s), flip(v[1], s))) for kind, v in (('c', vc), ('d', vd)) for k, s in enumerate(even)]
N, P = len(planes), [p for _, _, p in planes]

# the traces stated in the article
pair = [[trace(matmul(P[i], P[j])) for j in range(N)] for i in range(N)]
for i, j in combinations(range(N), 2):
    (k, x, _), (l, y, _) = planes[i], planes[j]
    want = {'a': F(1, 4), 'b': F(18, 25) if x == y else F(13, 25), 'c': F(2, 5), 'd': F(58, 125)}[k] if k == l else F(19, 25) if k + l == 'ad' else F(4, 5)
    check(pair[i][j] == num(want), f'tr(PQ) for {planes[i][:2]} and {planes[j][:2]}')
triple = {}
for i, j in combinations(range(N), 2):
    Q = matmul(P[i], P[j])
    for k in range(j + 1, N):
        triple[i, j, k] = total(times(Q[x][y], P[k][y][x]) for x in range(5) for y in range(5))
three = lambda *t: triple[tuple(sorted(t))]

# all permutations that preserve the traces, by backtracking
group = []
def extend(f):
    k = len(f)
    if k == N:
        group.append(tuple(f))
        return
    for c in range(N):
        if c not in f and all(pair[c][f[i]] == pair[k][i] for i in range(k)) and all(
                three(f[i], f[j], c) == three(i, j, k) for i, j in combinations(range(k), 2)):
            extend(f + [c])
extend([])

# the even sign changes and the cyclic shift generate a group of the same order
def moved(image):
    M = [list(row) for row in zip(*image)]                          # columns: the images of the basis vectors
    T = [list(row) for row in zip(*M)]
    return tuple(P.index(matmul(matmul(M, p), T)) for p in P)
basis = [[num(int(i == j)) for j in range(5)] for i in range(5)]
turn = [plane_vector(omega[1]), plane_vector(eta[1])]               # omega_1 -> omega_2, eta_1 -> eta_2
generators = [moved([flip(b, s) for b in basis[:3]] + basis[3:]) for s in even[1:]] + [moved([e(1), e(2), e(0)] + turn)]
closure = {tuple(range(N))}
while True:
    larger = closure | {tuple(g[i] for i in f) for f in closure for g in generators}
    if larger == closure:
        break
    closure = larger
check(set(group) == closure and len(group) == 12, 'the group is not the one stated')
orbits = sorted({tuple(sorted({g[i] for g in group})) for i in range(N)})
check([''.join(planes[i][0] for i in o) for o in orbits] == ['aaa', 'bbbbbb', 'cccc', 'dddd'], 'orbits')
print('17 exact projections of rank 2 in R^5, all tr(PQ) as stated, largest', max(pair[i][j][0] for i, j in combinations(range(N), 2)))
print('permutations that preserve tr(PQ) and tr(PQR):', len(group), '= the group generated by the even sign changes and the cyclic shift')
print('orbits:', ', '.join(f'({planes[o[0]][0]}) {len(o)}' for o in orbits))
