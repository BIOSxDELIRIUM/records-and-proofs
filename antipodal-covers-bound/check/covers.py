"""Antipodal covers of complete graphs: the bound of Theorem 1, the bound of Theorem 2, the finite test of Section 5 and the 47 parameter sets of the list.

Exact arithmetic, standard library only. Notation: k = n - 1, d = k - 1 - (r-1)c common neighbours of adjacent vertices, a = d + 1, b = c - 1,
p and -m the two eigenvalues besides k and -1.
"""
from fractions import Fraction as Q
from math import comb, isqrt
import sys
FIRST = [(65, 17, 3), (175, 50, 3), (251, 34, 6), (325, 55, 5), (336, 34, 8), (344, 75, 4), (353, 105, 3), (372, 81, 4), (441, 98, 4), (531, 162, 3), (540, 78, 6), (561, 171, 3), (568, 128, 4),
         (595, 50, 10), (601, 183, 3), (640, 144, 4), (721, 55, 11), (751, 171, 4), (833, 105, 7), (891, 162, 5), (1015, 316, 3), (1024, 235, 4), (1079, 338, 3), (1128, 81, 12), (1135, 127, 8), (1216, 136, 8), (1275, 297, 4)]
SECOND = [(66, 28, 2), (91, 40, 2), (120, 54, 2), (217, 100, 2), (244, 112, 2), (320, 150, 2), (364, 170, 2), (375, 175, 2), (508, 240, 2), (601, 287, 2), (603, 286, 2), (616, 294, 2), (676, 322, 2),
          (721, 343, 2), (868, 416, 2), (936, 448, 2), (1008, 486, 2), (1084, 522, 2), (1141, 551, 2), (1177, 570, 2)]
def parameters(n, r, c):
    """k, d, p, m or None if the eigenvalues or the multiplicities are not integers"""
    k = n - 1; d = k - 1 - (r - 1) * c; e = d - c; D = e * e + 4 * k; s = isqrt(D)
    if d < 0 or s * s != D or (e + s) % 2: return None
    p, m = (e + s) // 2, (s - e) // 2; return (k, d, p, m) if n * (r - 1) * p % (p + m) == 0 else None
def violates(n, r, c, x): k, d, p, m = x; a, b = d + 1, c - 1; return b >= 1 and m >= 4 and a * a + b * b > 2 * b * k
def metsch(k, d, c): a, b = d + 1, c - 1; return any(a > (2 * t - 1) * b and k < (t + 1) * a - comb(t + 1, 2) * b for t in range(1, k + 1) if (2 * t - 1) * b < a)
def brouwer_neumaier(k, d, c): return c == 2 and (2 * k < d * (d + 3) or (2 * k == d * (d + 3) and d > 2))      # with the remark on equality: only the pentagon, d = 2
def partitions(d, top, need):
    """partitions of d with parts at most top and sum of squares at least need"""
    if d == 0:
        if need <= 0: yield ()
        return
    for h in range(min(d, top), 0, -1):
        if d * h < need: return
        for P in partitions(d - h, h, need - h * h): yield (h,) + P
def second_test(k, d):
    """Section 5: True if numbers f(P, h) as in Lemma 6 are found, so that every local graph is a union of complete graphs with d + 1 vertices"""
    S = d * d + d + 1 - k
    if S < d: return False
    w = [min(h * h, S) for h in range(d + 1)]; T = list(partitions(d, d - 1, S)); f = []; A = []; B = []; margin = []
    for P in T:
        W, U = sum(w[h] for h in P), sum(h * h for h in P); low = {h: max(d - h, S - h * h) for h in set(P)}
        A.append({h: W - w[h] for h in low}); B.append({h: U - h * h for h in low}); assert all(A[-1][h] >= low[h] <= B[-1][h] for h in low)
        f.append({h: Q(low[h] * (A[-1][h] + B[-1][h] - low[h])) for h in low}); cost = d * sum(Q(w[h], h + 1) * (k - (h + 1) * (d + 1 - h)) for h in P); margin.append(sum(h * f[-1][h] for h in P) - cost)
    poor = [i for i in range(len(T)) if margin[i] < 1]; extra = {i: (1 - margin[i]) / d for i in poor}
    for i in poor: f[i] = {h: f[i][h] + extra[i] for h in f[i]}
    product = lambda i, j, h: A[i][h] * B[j][h] + A[j][h] * B[i][h]
    for i in range(len(T)):
        if i in extra: continue
        for h in f[i]: f[i][h] = min([f[i][h]] + [product(i, j, h) - f[j][h] for j in poor if h in f[j]])
    # final check of (a) in Lemma 6: for two types that were not enlarged it holds because all A, B >= l; the others are checked here
    if any(f[i][h] + f[j][h] > product(i, j, h) for j in poor for i in range(len(T)) for h in f[i] if h in f[j]): return False
    for i, P in enumerate(T):
        W, U = sum(w[h] for h in P), sum(h * h for h in P); cost = d * sum(Q(w[h], h + 1) * (k - (h + 1) * (d + 1 - h)) for h in P)
        if not sum(h * f[i][h] for h in P) > cost: return False
        for h in f[i]: l = max(d - h, S - h * h); assert i in extra or f[i][h] <= l * (A[i][h] + B[i][h] - l)
    return k < (d + 1) * (d + 2)
def excluded(n, r, c):
    x = parameters(n, r, c)
    if not x: return None
    k, d, p, m = x; return m >= 4 and (violates(n, r, c, x) or (c == 2 and second_test(k, d)))
if __name__ == "__main__":
    for t in FIRST:
        x = parameters(*t); k, d, p, m = x; c = t[2]; assert violates(*t, x) and not metsch(k, d, c) and not brouwer_neumaier(k, d, c)
        g = Q((t[1] - 1) * p, t[1] * (p + m)); q = next(q for q in range(d + 1) if 2 * (q - c + 1) * (d + 1 - q) <= (c - 1) * (k - d - 1) and 2 * q > d + c); assert q * (q + 1) > k and (d + 1 < p or 1 - g > Q(m, p + 1))
    print(len(FIRST), "parameter sets violate the bound of Theorem 1 and are outside the ranges of Metsch and of Brouwer and Neumaier")
    for t in SECOND:
        k, d, p, m = parameters(*t); assert m >= 4 and not violates(*t, (k, d, p, m)) and not metsch(k, d, 2) and brouwer_neumaier(k, d, 2) == (2 * k == d * (d + 3)) == (t == (66, 28, 2)) and second_test(k, d); print("  c = 2:", t, f"k = {k}, d = {d}: excluded by the test of Section 5", "(and by the case of equality of Brouwer and Neumaier)" if brouwer_neumaier(k, d, 2) else "", flush=True)
    for a in range(16, 400): assert violates(4 * a + 1, a + 1, 3, (4 * a, a - 1, a, 4))
    # a sample of covers that exist: Mathon's (q+1, r, (q-1)/r) for prime powers q, and quadrangles of order (s, t) with a spread, which give (st+1, s+1, t-1)
    exist = [(q + 1, r, (q - 1) // r) for q in (7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37, 41, 43, 47, 49) for r in range(2, q) if (q - 1) % r == 0 and (q % 2 == 0 or r % 2 == 1 or (q - 1) // r % 2 == 0)]
    exist += [(s * t + 1, s + 1, t - 1) for s, t in ((2, 4), (3, 5), (3, 9), (4, 4), (4, 16), (5, 25), (7, 9), (8, 8), (8, 64), (15, 17), (16, 16))]
    shown = [t for t in sorted(set(exist)) if t[2] >= 2 and parameters(*t)]; assert not any(excluded(*t) for t in shown); assert len(shown) == 26; print("controls:", len(shown), "parameter sets of covers that exist are not excluded")
    for d in range(64, 2000): assert d ** 3 * 16 * 4 <= d ** 4 and 225 * d > 576        # s <= d^2/2 and 15 sqrt(d) > 24 in the proof of Theorem 2
    if len(sys.argv) > 1:
        N = int(sys.argv[1]); found = [(n, r, c) for n in range(4, N + 1) for c in range(2, n) for r in range(2, (n - 2) // c + 2) if (x := parameters(n, r, c)) and violates(n, r, c, x)]; print(f"n <= {N}: {len(found)} parameter sets with integral eigenvalues and multiplicities violate the bound of Theorem 1")
    print("BOUND PASSED")
