"""Exact check: a basis of Sym_4 (I and 9 traceless involutions) in which no two traceless members commute.
R^4 = quaternions with basis 1,i,j,k; S_{a,b}(x) = a x b for unit imaginary quaternions a, b.
Members: (i, e) for e in E1 = {i,j,k}; (j, e) for e in E2 = R.E1; (k, e) for e in E3 = R'.E1, with rational
rotations R, R'.  Standard library only (fractions)."""
from fractions import Fraction as F
from itertools import combinations

def qmul(p, q):
    a1, b1, c1, d1 = p; a2, b2, c2, d2 = q
    return (a1*a2 - b1*b2 - c1*c2 - d1*d2,
            a1*b2 + b1*a2 + c1*d2 - d1*c2,
            a1*c2 - b1*d2 + c1*a2 + d1*b2,
            a1*d2 + b1*c2 - c1*b2 + d1*a2)

def mat(a, b):
    """matrix of x -> a x b in the basis 1,i,j,k (columns = images of basis vectors)"""
    basis = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
    cols = [qmul(qmul(a, e), b) for e in basis]
    return [[F(cols[c][r]) for c in range(4)] for r in range(4)]

def mm(A, B): return [[sum(A[i][k]*B[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
def tr(A): return sum(A[i][i] for i in range(4))
I4 = [[F(int(i == j)) for j in range(4)] for i in range(4)]

R = [[F(2, 3), F(-1, 3), F(2, 3)], [F(2, 3), F(2, 3), F(-1, 3)], [F(-1, 3), F(2, 3), F(2, 3)]]
Rp = [[F(2, 7), F(3, 7), F(6, 7)], [F(3, 7), F(-6, 7), F(2, 7)], [F(6, 7), F(2, 7), F(-3, 7)]]
def col(M, c): return (F(0), M[0][c], M[1][c], M[2][c])
E1 = [(0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
E2 = [col(R, c) for c in range(3)]
E3 = [col(Rp, c) for c in range(3)]
for E in (E2, E3):   # orthonormal
    for x in E:
        for y in E:
            assert sum(p*q for p, q in zip(x, y)) == (1 if x == y else 0)
members = [mat(E1[0], e) for e in E1] + [mat(E1[1], e) for e in E2] + [mat(E1[2], e) for e in E3]
for S in members:
    assert all(S[i][j] == S[j][i] for i in range(4) for j in range(4)), "symmetric"
    assert mm(S, S) == I4, "involution"
    assert tr(S) == 0, "trace 0"
for S, T in combinations(members, 2):
    assert tr(mm(S, T)) == 0, "orthogonal"
comm = sum(1 for S, T in combinations(members, 2) if mm(S, T) == mm(T, S))
anti = sum(1 for S, T in combinations(members, 2) if mm(S, T) == [[-x for x in r] for r in mm(T, S)])
print(f"I and 9 traceless involutions, pairwise orthogonal: a basis of Sym_4. commuting pairs: {comm}, "
      f"anticommuting pairs: {anti}, others: {36-comm-anti}")
assert comm == 0
print("CHECK PASSED")
