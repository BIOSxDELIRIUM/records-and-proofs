#!/usr/bin/env python3
"""32 lines in R^16 with squared chordal distance 1 - 1/(15 + 6*sqrt(6)) = 0.966326495188..., checked in exact arithmetic.

Two symmetric weighing matrices with zero diagonal and complementary supports: A = W(16,9), B = W(16,6)
(A A = 9 I, B B = 6 I, every off-diagonal place is used by exactly one of them). Put a = sqrt 9, b = sqrt 6,
mu = 1/(a+b), c = (a-b)/(a+b), so that 1+c = 2a mu and 1-c = 2b mu. The 32 x 32 matrix

        G = [[ I + mu (A+B),  c I + mu (A-B) ],
             [ c I + mu (A-B),  I + mu (A+B) ]]

has unit diagonal. In the basis (u,u)/sqrt2, (u,-u)/sqrt2 it is block diagonal with the blocks
(1+c) I + 2 mu A = 2 mu (a I + A)  and  (1-c) I + 2 mu B = 2 mu (b I + B).  Since A A = a a I, the eigenvalues
of A are +a and -a, eight each (trace zero), so the first block is positive semidefinite of rank 8; the same for
the second.  So G is the Gram matrix of 32 unit vectors in R^16.  Its off-diagonal entries are +-mu and c, and
c < mu because a - b = 3 - sqrt 6 < 1.  Hence every two of the 32 lines have |<x,y>| <= mu, and the squared chordal
distance is 1 - mu^2 = 1 - 1/(15 + 6 sqrt 6).

Run: python3 lines_16_32.py [out.txt]   (only integers are used for the proof; NumPy is not needed)
"""
import sys

if not __debug__:
    raise SystemExit('run this without -O: its checks are assert statements')
A = """.-+..-..-++.+-+.
-..+-...--.+++.+
+..+...--.--+.--
.++...-..+-+.--+
.-...+-.-++.-+-.
-...+..-++.-++.+
...--..-+.+++.--
..-..--..+-+.++-
---.-++..+-..-..
+-.+++.++..++...
+.--+.+--..+...+
.+-+.-++.++...-.
+++.-++..+...++.
-+.-++.+-...+..-
+.---.-+...-+..+
.+-+.+--..+..-+.""".split()
B = """...--.+-...+...-
..-..---..-...-.
.-..-+-..+...-..
-...++.--...+...
-.-+...+...+...-
.-++..+...-...-.
+--..+...-...+..
--.-+...+...-...
...-...+...-+.--
..+...-...-..++-
.-...-...-..+-+.
+...+...-...--.-
...+...-+.+-...-
..-...+..+--..+.
.-...-..-++..+..
-...-...--.--...""".split()
M = lambda s: [[{"+": 1, "-": -1, ".": 0}[c] for c in row] for row in s]
A, B, n = M(A), M(B), 16
prod = lambda X, Y: [[sum(X[i][k] * Y[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
for W, w in ((A, 9), (B, 6)):
    assert all(W[i][j] == W[j][i] for i in range(n) for j in range(n)) and all(W[i][i] == 0 for i in range(n))
    assert prod(W, W) == [[w * (i == j) for j in range(n)] for i in range(n)]
assert all(abs(A[i][j]) + abs(B[i][j]) == (i != j) for i in range(n) for j in range(n))
print("exact checks passed: A = W(16,9), B = W(16,6), symmetric, zero diagonal, complementary supports")
print("so there are 32 lines in R^16 with squared chordal distance 1 - 1/(15 + 6 sqrt 6) = %.12f" % (1 - 1 / (15 + 6 * 6 ** 0.5)))
if len(sys.argv) > 1:                      # floating-point coordinates: columns of sqrt(2 mu (a I + A)) restricted to the +a eigenspace
    a, b = 3.0, 6.0 ** 0.5; mu = 1 / (a + b)
    def half(W, r):                        # 2mu(rI+W) = (mu / r) (rI+W)^2 because W^2 = r^2 I: a square root without eigenvectors
        P = [[(W[i][j] + r * (i == j)) for j in range(n)] for i in range(n)]
        basis = []
        for row in P:                      # Gram-Schmidt on the columns gives coordinates in the 8-dimensional image
            v = row[:]
            for q in basis:
                s = sum(x * y for x, y in zip(v, q)); v = [x - s * y for x, y in zip(v, q)]
            l = sum(x * x for x in v) ** 0.5
            if l > 1e-9: basis.append([x / l for x in v])
        assert len(basis) == 8
        return [[sum(P[i][k] * q[k] for k in range(n)) * (mu / r) ** 0.5 for q in basis] for i in range(n)]
    U, V = half(A, a), half(B, b)          # <U_i,U_j> = mu (a I + A)_ij ,  <V_i,V_j> = mu (b I + B)_ij
    rows = [U[i] + V[i] for i in range(n)] + [U[i] + [-x for x in V[i]] for i in range(n)]
    open(sys.argv[1], "w").write("".join(",".join("%.17g" % x for x in r) + "\n" for r in rows))
    print("wrote", sys.argv[1])
