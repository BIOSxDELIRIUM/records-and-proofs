"""Exact check of the rank 18 block K and of the 404 copies of E8 that build a Moore lattice of rank 3250.

Uses only integers and fractions. Reads data/lattice18.json with S (Gram matrix), A (operator: column b holds the coordinates of the
image of the b-th basis vector, so the image of the coordinate column x is A x) and j (coordinates of the vector j). A is the matrix M18
of the Lean file."""
import json, os, sys
from fractions import Fraction as F

here = os.path.dirname(os.path.abspath(__file__))
d = json.load(open(os.path.join(here, "..", "data", "lattice18.json")))
S, A, j = d["S"], d["A"], d["j"]
n = 18

def mul(X, Y): return [[sum(a * b for a, b in zip(r, c)) for c in zip(*Y)] for r in X]
def pivots(M):
    """LDL^T over the rationals; returns the pivots. All positive <=> positive definite; product = determinant."""
    M = [[F(x) for x in r] for r in M]; out = []
    for k in range(len(M)):
        p = M[k][k]; out.append(p)
        if p <= 0: break
        for i in range(k + 1, len(M)):
            f = M[i][k] / p
            if f: M[i] = [x - f * y for x, y in zip(M[i], M[k])]
    return out
def rank(M):
    M = [[F(x) for x in r] for r in M]; r = 0
    for c in range(len(M[0])):
        p = next((i for i in range(r, len(M)) if M[i][c]), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        for i in range(r + 1, len(M)):
            f = M[i][c] / M[r][c]
            if f: M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        r += 1
    return r
def prod(v):
    q = F(1)
    for x in v: q *= x
    return q

def symmetric(X): return all(X[a][b] == X[b][a] for a in range(len(X)) for b in range(a))
ok = {}
ok["S symmetric, integral"] = symmetric(S) and all(isinstance(x, int) for r in S for x in r)
p = pivots(S); ok["S positive definite"] = len(p) == n and min(p) > 0
ok["det S = 1"] = prod(p) == 1
ok["A integral and self-adjoint (S*A symmetric)"] = symmetric(mul(S, A)) and all(isinstance(x, int) for r in A for x in r)
Sj = [sum(a * b for a, b in zip(r, j)) for r in S]
A2 = mul(A, A)
ok["A^2 + A = 56 + j(j.)"] = all(A2[a][b] + A[a][b] == 56 * (a == b) + j[a] * Sj[b] for a in range(n) for b in range(n))
ok["A j = 57 j"] = all(sum(a * b for a, b in zip(r, j)) == 57 * x for r, x in zip(A, j))
ok["j.j = 3250"] = sum(a * b for a, b in zip(j, Sj)) == 3250
ok["x.x = x.j (mod 2) on a basis"] = all((S[i][i] - Sj[i]) % 2 == 0 for i in range(n))
m7 = n - rank([[A[a][b] - 7 * (a == b) for b in range(n)] for a in range(n)])
m8 = n - rank([[A[a][b] + 8 * (a == b) for b in range(n)] for a in range(n)])
ok["eigenvalues 57, 7 (9 times), -8 (8 times)"] = (m7, m8) == (9, 8)
from math import gcd
g = 0
for x in j: g = gcd(g, x)
ok["j is primitive"] = g == 1

E8 = [[2 * (a == b) for b in range(8)] for a in range(8)]
for a, b in ((0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (4, 7)): E8[a][b] = E8[b][a] = -1
p = pivots(E8); ok["E8: even, positive definite, det 1"] = len(p) == 8 and min(p) > 0 and prod(p) == 1
ok["l^2 + l = 56 for l = 7 and l = -8"] = all(l * l + l == 56 for l in (7, -8))
ok["rank 18 + 8*(215+189) = 3250"] = 18 + 8 * (215 + 189) == 3250
ok["multiplicities 1, 1729, 1520 and trace 0"] = (9 + 8 * 215, 8 + 8 * 189) == (1729, 1520) and 57 + 7 * 1729 - 8 * 1520 == 0
B = [[(A[a][b] - (a == b) + j[a] * Sj[b]) % 3 for b in range(n)] for a in range(n)]; r3 = 0        # A - I + J over F_3, J x = (x.j) j
for c in range(n):
    q = next((i for i in range(r3, n) if B[i][c]), None)
    if q is None: continue
    B[r3], B[q] = B[q], B[r3]
    for i in range(r3 + 1, n):
        f = B[i][c] * B[r3][c] % 3
        if f: B[i] = [(x - f * y) % 3 for x, y in zip(B[i], B[r3])]
    r3 += 1
ok["rank of A - I + J over F_3 is 2 (6 and -9 on the copies of E8 vanish mod 3)"] = r3 == 2
for k, v in ok.items(): print("ok  " if v else "FAIL", k)
print("LATTICE CHECK", "PASSED" if all(ok.values()) else "FAILED"); sys.exit(not all(ok.values()))
