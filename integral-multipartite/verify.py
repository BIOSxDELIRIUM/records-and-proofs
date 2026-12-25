#!/usr/bin/env python3
"""Integral and distance integral complete multipartite graphs with s distinct part sizes, for every s. Standard library, exact arithmetic.
Checks the constructions of README.md on many choices, the examples, and the formulas for the spectra on full matrices."""
import itertools, math, random
from fractions import Fraction
if not __debug__: raise SystemExit("run without -O: the checks are assertions")

def F(u, ps, as_):            # the s eigenvalues of D + 2I that depend on the multiplicities are the roots of F
    return math.prod(u - p for p in ps) - sum(a * p * math.prod(u - q for q in ps if q != p) for p, a in zip(ps, as_))

def good(ps, as_, rs):        # F is monic of degree s, so s distinct integer roots are all of its roots
    return (len(ps) == len(as_) == len(rs) == len(set(rs)) and list(ps) == sorted(set(ps)) and min(ps) > 0 and min(as_) > 0
            and all(F(r, ps, as_) == 0 for r in rs))

def step(ps, as_, rs, q):
    assert q > max(rs)
    P = math.prod(q - p for p in ps)
    assert all(P % (q - p) == 0 for p in ps)
    return ps + [q], [a * (1 + q * P // (q - p)) for p, a in zip(ps, as_)] + [math.prod(q - r for r in rs)], rs + [q + q * P]

def charpoly_at(M, x):        # det(xI - M) by fraction-free elimination
    n = len(M); A = [[(x if i == j else 0) - M[i][j] for j in range(n)] for i in range(n)]; sign, prev = 1, 1
    for k in range(n - 1):
        if A[k][k] == 0:
            s = next((i for i in range(k + 1, n) if A[i][k]), None)
            if s is None: return 0
            A[k], A[s] = A[s], A[k]; sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n): A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[-1][-1]

def distances(ps, as_):       # by breadth-first search in the graph itself
    part = [i for i, p in enumerate(p for p, a in zip(ps, as_) for _ in range(a)) for _ in range(p)]; n = len(part); D = []
    for s in range(n):
        d = {s: 0}; line = [s]
        for x in line:
            for y in range(n):
                if part[x] != part[y] and y not in d: d[y] = d[x] + 1; line.append(y)
        D.append([d[y] for y in range(n)])
    return D

def A(x, ps, as_):            # the s eigenvalues of the adjacency matrix that depend on the multiplicities are the roots of A
    return math.prod(x + p for p in ps) - sum(a * p * math.prod(x + q for q in ps if q != p) for p, a in zip(ps, as_))

def integral(ps, as_, rs):    # A is monic of degree s, so s distinct integer roots are all of its roots
    return (len(ps) == len(as_) == len(rs) == len(set(rs)) and list(ps) == sorted(set(ps)) and min(ps) > 0 and min(as_) > 0
            and all(A(r, ps, as_) == 0 for r in rs))

def theorem1(P, T):
    s = len(P); assert all(P[i] < T[i] < P[i + 1] for i in range(s - 1)) and len(T) == s - 1
    c = [Fraction(math.prod(t - x for t in T), math.prod(y - x for y in P if y != x)) for x in P]; assert min(c) > 0
    N = math.lcm(*(x.denominator for x in c)); K = math.lcm(N, *(y - x for x, y in itertools.combinations(P, 2)))
    ps, ts = [1 + K * (x - P[0]) for x in P], [1 + K * (x - P[0]) for x in T]
    assert all(math.gcd(x, y) == 1 for x, y in itertools.combinations(ps, 2))
    M = math.prod(ps); L = M * (-pow(M, -1, N) % N or N) if N > 1 else M
    assert L % N == N - 1 and all(L % p == 0 and (p + L) % (p * N) == 0 for p in ps)
    return ps, [int((p + L) * x / p) if ((p + L) * x / p).denominator == 1 else 0 for p, x in zip(ps, c)], [L] + [-t for t in ts]

# the formulas for the whole spectra, against det(xI - D) and det(xI - adjacency matrix) at n + 1 points
for ps, as_ in (([1, 3], [4, 1]), ([1, 2], [2, 2]), ([2, 3], [1, 2]), ([1, 2, 4], [1, 2, 1]), ([2, 5], [2, 1])):
    D = distances(ps, as_); n = len(D)
    for x in range(-3, n - 2):
        assert charpoly_at(D, x) == (x + 2) ** sum(a * (p - 1) for p, a in zip(ps, as_)) * math.prod((x + 2 - p) ** (a - 1) for p, a in zip(ps, as_)) * F(x + 2, ps, as_)
    J = [[int(d == 1) for d in row] for row in D]
    for x in range(-3, n - 2):
        assert charpoly_at(J, x) == x ** sum(a * (p - 1) for p, a in zip(ps, as_)) * math.prod((x + p) ** (a - 1) for p, a in zip(ps, as_)) * A(x, ps, as_)
print("spectrum formulas: agree with the characteristic polynomials of the full matrices for 5 graphs")

for s in range(1, 13): assert integral(*theorem1([2 * i for i in range(s)], [2 * i + 1 for i in range(s - 1)]))
print("Theorem 1, s = 3:", theorem1([0, 2, 4], [1, 3]), "and s = 1, ..., 12: integral")
random.seed(3)
for _ in range(400):
    x = sorted(random.sample(range(60), 2 * random.randint(2, 8) - 1)); ps, as_, rs = theorem1(x[0::2], x[1::2])
    assert integral(ps, as_, rs) and not integral(ps, [as_[0] + 1] + as_[1:], rs) and not integral(ps, as_, [rs[0] + 1] + rs[1:])
print("Theorem 1: 400 random choices of P and T, all integral")

# the corollary: twice the multiplicities, and the other matrices
def families(kind, ps, as_):  # eigenvalue on the vectors with sum 0 in one part; on those constant on the parts of one size; the sign of J on the rest
    n = sum(p * a for p, a in zip(ps, as_))
    return {"A": ([0] * len(ps), [-p for p in ps], 1), "D": ([-2] * len(ps), [p - 2 for p in ps], 1), "Q": ([n - p for p in ps], [n - 2 * p for p in ps], 1),
            "S": ([-1] * len(ps), [2 * p - 1 for p in ps], -1), "L": ([n - p for p in ps], [n] * len(ps), -1), "DQ": ([n + p - 4 for p in ps], [n + 2 * p - 4 for p in ps], 1)}[kind]

def rest(x, kind, ps, as_):   # characteristic polynomial on the vectors that depend only on the size of the part
    _, d, sign = families(kind, ps, as_)
    return math.prod(x - e for e in d) - sign * sum(a * p * math.prod(x - e for j, e in enumerate(d) if j != i) for i, (p, a) in enumerate(zip(ps, as_)))

def matrix(kind, D):
    n = len(D); adj = [[int(d == 1) for d in row] for row in D]; plus = lambda M, s: [[s * M[i][j] + (sum(M[i]) if i == j else 0) for j in range(n)] for i in range(n)]
    return {"A": adj, "D": D, "Q": plus(adj, 1), "L": plus(adj, -1), "DQ": plus(D, 1), "S": [[int(i != j) - 2 * adj[i][j] for j in range(n)] for i in range(n)]}[kind]

def doubled(ps, as_, rs, kind):   # rs: the roots of A (kind "QS") or of F (kind "DQ") for the graph itself
    b = [2 * a for a in as_]; n = sum(p * a for p, a in zip(ps, b))
    want = [("Q", [n + 2 * r for r in rs]), ("S", [-2 * r - 1 for r in rs])] if kind == "QS" else [("DQ", [n - 4 + 2 * r for r in rs])]
    return len(set(rs)) == len(ps) == len(set(ps)) and min(b) > 0 and all(rest(x, k, ps, b) == 0 for k, xs in want for x in xs)

for ps, as_ in (([1, 3], [4, 1]), ([1, 2], [2, 2]), ([2, 3], [1, 2]), ([1, 2, 4], [1, 2, 1]), ([2, 5], [2, 1])):
    D = distances(ps, as_); n = len(D)
    for kind in ("A", "D", "Q", "S", "L", "DQ"):
        one, two, _ = families(kind, ps, as_); M = matrix(kind, D)
        for x in range(-3, n - 2):
            assert charpoly_at(M, x) == math.prod((x - e) ** (a * (p - 1)) * (x - d) ** (a - 1) for p, a, e, d in zip(ps, as_, one, two)) * rest(x, kind, ps, as_)
random.seed(7)
for k in range(150):
    x = sorted(random.sample(range(60), 2 * random.randint(1, 8) - 1)); ps, as_, rs = theorem1(x[0::2], x[1::2]); assert doubled(ps, as_, rs, "QS") and not doubled(ps, [as_[0] + 1] + as_[1:], rs, "QS")
    p, a = random.randint(1, 9), random.randint(1, 9); g = ([p], [a], [p * (1 + a)])
    for _ in range(random.randint(1, 4)): g = step(*g, max(g[2]) + random.randint(1, 5))
    assert doubled(*g, "DQ") and not doubled(g[0], [g[1][0] + 1] + g[1][1:], g[2], "DQ")
assert doubled([1, 17, 33], [1473, 58, 45], [3927, -9, -25], "QS") and doubled([1, 3, 10], [284, 91, 8], [2, 9, 640], "DQ")
print("corollary: 300 graphs with doubled multiplicities, integral for Q and S or for D^Q")

eight = ([1, 20, 37, 45, 79, 86, 110, 133],
         [37751318660110106094868928, 1262763161579099110802067, 127386622217328857704100, 139604047007919192871543,
          32589930754047502581080, 208018925160622538773785, 26335684173063285147735, 272700648790157754807823],
         [133632412670600853519323483, -11, -34, -42, -65, -80, -105, -115])
assert integral(*eight); print("s = 8: part sizes", eight[0], "integral,", sum(p * a for p, a in zip(*eight[:2])), "vertices")

random.seed(1); tried = 0
for _ in range(300):
    # a = 1 is a single part, not yet a graph with distances; the step needs only its polynomial and gives at least two parts
    p, a = random.randint(1, 9), random.randint(1, 9); g = ([p], [a], [p * (1 + a)]); assert good(*g)
    for _ in range(4): g = step(*g, max(g[2]) + random.randint(1, 5)); assert good(*g); tried += 1
print(f"step s -> s+1: {tried} random steps, up to s = 5, all distance integral")

g = ([1], [1], [2])
for q in (3, 10, 6311): g = step(*g, q); assert good(*g); print(f"s = {len(g[0])}: part sizes {g[0]}, multiplicities {g[1]}, roots {g[2]}")
small = {5: ([5, 15, 23, 30, 37], [15956, 4835, 991, 3039, 1428], [9, 20, 25, 35, 319125]),
         6: ([10, 17, 25, 32, 40, 51], [7013736, 4790139, 3567513, 1040169, 3166814, 4384299], [12, 20, 29, 34, 45, 624314800]),
         7: ([2, 10, 14, 19, 29, 37, 41], [264046507569064, 53122731554438, 9884970893184, 8825796947212, 15404528143280, 3694083216672, 17162310471096], [5, 13, 17, 23, 34, 38, 2652467189671054])}
for s, (ps, as_, rs) in small.items():
    assert good(ps, as_, rs) and math.gcd(*ps) == 1 and not good(ps, [as_[0] - 1] + as_[1:], rs) and not good(ps, as_, rs[:-1] + [rs[-1] + 1])
    print(f"s = {s}: part sizes {ps}, {sum(a * p for a, p in zip(as_, ps))} vertices, distance integral")
print("ALL CHECKS PASSED")
