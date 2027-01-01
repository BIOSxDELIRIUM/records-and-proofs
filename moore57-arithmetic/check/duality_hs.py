"""The duality between a set T of branches and the complementary set, tested on the Hoffman-Singleton graph (degree 7).

Degree 57: dim K_7(T) = 55t - 1463 + dim K_-8(T'),  dim K_-8(T) = 55t - 1672 + dim K_7(T').
Degree  7: dim K_2(T) =  5t -   14 + dim K_-3(T'),  dim K_-3(T) =  5t -   21 + dim K_2(T').
K_l(T) = functions on the leaves of T with zero sum on every branch of T and Hf = l f, H the graph on these leaves.
Exact elimination over the rationals, all 128 sets T, two roots."""
import itertools, sys
from fractions import Fraction as F
from sign_identity import hoffman_singleton
def rank(M):
    M = [[F(x) for x in r] for r in M]; r = 0
    for c in range(len(M[0]) if M else 0):
        p = next((i for i in range(r, len(M)) if M[i][c]), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        for i in range(r + 1, len(M)):
            if M[i][c]: f = M[i][c] / M[r][c]; M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        r += 1
    return r
A = hoffman_singleton(); bad = 0
for root in (0, 31):
    B = [y for y in range(50) if A[root][y]]; leaves = [[z for z in range(50) if A[b][z] and z != root] for b in B]
    def K(T, l):
        V = [z for b in T for z in leaves[b]]
        if not V: return 0
        eq = [[A[x][y] - l * (x == y) for y in V] for x in V] + [[int(y in leaves[b]) for y in V] for b in T]
        return len(V) - rank(eq)
    table = {}
    for t in range(8):
        for T in itertools.combinations(range(7), t):
            C = [b for b in range(7) if b not in T]; a, b_, c, d = K(T, 2), K(T, -3), K(C, 2), K(C, -3)
            bad += a != 5 * t - 14 + d; bad += b_ != 5 * t - 21 + c; table.setdefault(t, set()).add((a, b_))
    print(f"root {root}: (dim K_2, dim K_-3) by number of branches:", {t: sorted(s) for t, s in table.items()}, flush=True)
print("degree 57, t = 27: dim K_7 >=", 55 * 27 - 1463, "; t = 26:", 55 * 26 - 1463)
print("DUALITY CHECK", "FAILED" if bad else "PASSED"); sys.exit(bad > 0)
