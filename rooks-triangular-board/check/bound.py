"""Tests for Section 3: Lemmas 4-7 and the final inequality, in exact arithmetic on many triples of sets with property (1).

These are tests of the written proof, not a replacement for it. Standard library only.
"""
import random
from fractions import Fraction as Q
def triple(N, kind, rng):
    """S1, S2, S3 in [0,N], each with 0, without u+v+w = N"""
    if kind == "even": return [{u for u in range(N + 1) if (u % 2 == 0 if N % 2 else 3 * u < N)} for _ in range(3)]      # even numbers, or an interval if N is even
    S = [{0}, {0}, {0}]; order = [(i, u) for i in range(3) for u in range(1, N + 1)]; rng.shuffle(order)
    if kind == "small first": order.sort(key=lambda t: t[1] + rng.random() * N / 3)
    for i, u in order:
        a, b = S[(i + 1) % 3], S[(i + 2) % 3]
        if all(N - u - v not in b for v in a): S[i].add(u)
    if kind == "thin": S = [{u for u in s if u == 0 or rng.random() < .7} for s in S]
    return S
def free(N, S): return all(N - u - v not in S[2] for u in S[0] for v in S[1])
def test(N, S, offsets):
    assert free(N, S) and all(0 in s for s in S)
    s = [len(x) for x in S]; total = sum(s); F = lambda i, t: sum(1 for u in S[i] if u <= t); M = lambda t: sum(F(i, t) for i in range(3)); sigma = sum(map(sum, S))
    e = {(i, j): N + 1 - s[i] - s[j] for i, j in ((0, 1), (0, 2), (1, 2))}; assert min(e.values()) >= 0; delta = Q(sum(e.values()), 2); assert delta == Q(3 * (N + 1), 2) - total and delta <= Q(3 * (N - 1), 2)
    other = {0: (1, 2), 1: (0, 2), 2: (0, 1)}
    for t in range(N + 1):
        assert all(2 * F(i, t) <= t + 2 + e[other[i]] for i in range(3))                       # Lemma 4
        assert 2 * (M(t) + M(N - t)) <= 3 * N + 2 * delta + 9                                  # Lemma 5
    assert sigma >= Q(3, 4) * (N * N - 1) - Q(3, 2) * (N + 1) * delta                          # Lemma 6
    a = offsets; n = N + sum(a); best = 0
    for beta in (Q(0), Q(2, 7 * N), Q(1, 2 * N)):
        psi = lambda i: min(Q(1, 2), Q(1, 3) + beta * (Q(N, 3) + i)); middle = lambda u: Q(1, 3) + beta * (Q(N, 3) - u)
        def weight(x):  # x = value minus offset
            return psi(-x) if x < 0 else middle(x) if x <= N else Q(0)
        for x in range(n + 1):
            for y in range(n + 1 - x):
                z = n - x - y; assert weight(x - a[0]) + weight(y - a[1]) + weight(z - a[2]) <= 1   # no cell has more than weight 1
        value = sum(psi(i) for c in a for i in range(1, c + 1)) + sum(middle(u) for c in S for u in range(N + 1) if u not in c)
        assert value == sum(psi(i) for c in a for i in range(1, c + 1)) + (N + 1) * (1 - beta * N / 2) - total * (Q(1, 3) + beta * N / 3) + beta * sigma   # Lemma 7
        if beta != Q(1, 2 * N): best = max(best, value)
    # best >= c n - 3/7 with c = (10 + sqrt 10)/30, that is 30 (best + 3/7) - 10 n >= sqrt(10) n
    d = 30 * (best + Q(3, 7)) - 10 * n; assert d >= 0 and d * d >= 10 * n * n
    return best - Q(3, 7) * (n + 1)
if __name__ == "__main__":
    rng = random.Random(57); cnt = 0
    for N in range(1, 26):
        for kind in ("random", "small first", "thin", "even"):
            for _ in range(3): test(N, triple(N, kind, rng), [rng.randrange(0, N + 2) for _ in range(3)]); cnt += 1
    print(cnt, "triples of sets: Lemmas 4-7 and the bound of Theorem 2 hold")
    # the last step: max of the two bounds (2) and (3) for all small values of N and T, c n - 3/7 is at most this maximum
    for N in range(1, 400):
        for T in range(0, 3 * N + 1):
            a = Q(T, 3); G = Q(3, 7) * a + a * a / (7 * N) if 4 * a <= N else Q(3, 7) * Q(N, 4) + Q(N, 112) + (a - Q(N, 4)) / 2
            b = max(Q(T, 3) + Q(N, 2), Q(3 * N, 7) - Q(3, 7) + 3 * G); n = N + T; d = 30 * (b + Q(3, 7)) - 10 * n; assert d * d >= 10 * n * n and d >= 0, (N, T)
    print("final inequality: N < 400, T <= 3N"); print("LOWER BOUND PASSED")
