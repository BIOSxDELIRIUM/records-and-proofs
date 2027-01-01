"""The hypotheses of the extension theorem for the whole partial graph P: root, its 57 neighbours and the leaves of t = 23 branches.

P has m0 = 1 + 57 + 56*23 = 1346 vertices. The space of functions splits into U (supported on leaves, zero sum on every branch)
and W (constant on the leaves of every branch), dim W = 1 + 57 + 23 = 81. X preserves both, and J vanishes on U.
On U the two inequalities are the ones proved in partial_graph.py (strict). On W they depend only on t; here they are
checked exactly, for every t from 1 to 57, in the basis root, neighbours, indicator vectors of branches.
Output: both forms are positive semidefinite on W, of rank 57 for t >= 2."""
from fractions import Fraction as F
import sys

def form(t, c, s, d):
    """Matrix on W of the quadratic form c*I + s*X + d*J, basis: root, 57 neighbours, t branch indicators (norm 56)."""
    n = 58 + t; size = [1] * 58 + [56] * t
    def x(a, b):                      # number of edges between blocks a and b (ordered), i.e. 1_a^T X 1_b
        a, b = min(a, b), max(a, b)
        if a == 0: return 1 if 1 <= b <= 57 else 0
        if a <= 57: return 56 if b >= 58 and b - 58 == a - 1 else 0
        return 56 if a != b else 0
    return [[c * (size[a] if a == b else 0) + s * x(a, b) + d * size[a] * size[b] for b in range(n)] for a in range(n)]

def psd_rank(M):
    """Rational LDL^T. Returns the rank if M is positive semidefinite, otherwise None."""
    M = [[F(x) for x in r] for r in M]; n = len(M); r = 0
    for k in range(n):
        p = M[k][k]
        if p < 0: return None
        if p == 0:
            if any(M[k][l] for l in range(k + 1, n)): return None
            continue
        r += 1; row = M[k]
        for i in range(k + 1, n):
            f = row[i] / p
            if f:
                Mi = M[i]
                for l in range(i, n): Mi[l] -= f * row[l]
        for i in range(k + 1, n): M[i][k] = F(0)
    return r

bad = 0
ts = range(1, 58) if "--all" in sys.argv else (1, 2, 3, 23, 26, 27, 57)
for t in ts:
    plus, minus = psd_rank(form(t, F(8), 1, F(-1, 50))), psd_rank(form(t, F(7), -1, F(1, 65)))
    if plus is None or minus is None or (t >= 2 and (plus, minus) != (57, 57)): bad += 1
    print(f"t = {t:2}: rank of X+8I-J/50 on W: {plus}, rank of 7I-X+J/65 on W: {minus}", flush=True)
    if t == 23: print(f"   P: ranks {55 * t + plus} and {55 * t + minus}; Theorem 4 needs at most 1726 and 1517 for (a), 1725 and 1516 for (b)"); bad += not (55 * t + plus <= 1725 and 55 * t + minus <= 1516)
print("WHOLE GRAPH CHECK", "FAILED" if bad else "PASSED"); sys.exit(bad > 0)
