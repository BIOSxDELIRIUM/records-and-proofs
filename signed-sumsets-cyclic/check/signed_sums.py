"""Minimum size of signed sumsets in cyclic groups: complete enumerations against Theorem 1 and against Conjecture D.38. Standard library only.

Sets of residues modulo n are bit masks. rho(n, m, s) is the smallest number of sums of at most s terms +-a with a in A, over all sets A of m residues.
"""
from itertools import combinations
def v(x): return x & -x                                                     # the largest power of 2 that divides x
def f(d, m, s): return d * (1 + s * (-(-m // d) - 1))
def divisors(n): return [d for d in range(1, n + 1) if n % d == 0]
def conjecture(n, m, s):                                                    # the number M(n, m, s), exactly as it is defined in the book
    return min(f(d, m, s) if v(n) >= v(d * -(-m // d)) else f(d, m + d, s) for d in divisors(n))
def smallest_odd(n, m, s): return min(f(d, m, s) for d in divisors(n) if -(-m // d) % 2)
def theorem(n, m, s): return min(smallest_odd(n, m, s), s * m + n % 2)
def sums(A, n, steps):
    """sizes of the sets of sums of at most 1, ..., steps terms +-a"""
    full = (1 << n) - 1; shifts = {a % n for a in A} | {-a % n for a in A}; S = 1; out = []
    for _ in range(steps):
        T = S
        for a in shifts: T |= (S << a | S >> (n - a)) & full
        S = T; out.append(bin(S).count("1"))
    return out
A = (0, 1, 11, 21); members = {(e * a + g * b) % 22 for a in A for b in A for e in (-1, 0, 1) for g in (-1, 0, 1)}
assert members == {0, 1, 2, 10, 11, 12, 20, 21} and sums(A, 22, 2)[1] == 8 and conjecture(22, 4, 2) == 9
assert [f(1, 8 - 3, 2), f(2, 6, 2), f(11, 4, 2), f(22, 4, 2)] == [9, 10, 11, 22]
quads = [sums(B, 22, 2)[1] for B in combinations(range(22), 4)]; assert len(quads) == 7315 and min(quads) == 8
print("modulo 22:", *A, "have the sums", *sorted(members), "- eight, the conjecture says nine; no four residues have fewer")
count = 0
for n in range(1, 17):                                                      # every set A
    for m in range(1, n + 1):
        low = [n] * 4
        for A in combinations(range(n), m): low = list(map(min, low, sums(A, n, 4)))
        for s in range(1, 5): assert low[s - 1] == theorem(n, m, s), (n, m, s); count += 1
print(f"n <= 16, s <= 4: all sets, {count} values agree with the theorem")
count = wrong = 0
for n in range(1, 31):                                                      # every symmetric set that contains 0
    pairs = [(x, n - x) for x in range(1, (n + 1) // 2)] + ([(n // 2,)] if n % 2 == 0 else []); low = [[n] * 6 for _ in range(n + 1)]
    for c in range(1 << len(pairs)):
        B = [0] + [x for i, p in enumerate(pairs) if c >> i & 1 for x in p]; low[len(B)] = list(map(min, low[len(B)], sums(B, n, 6)))
    for m in range(n - 1, 0, -1): low[m] = list(map(min, low[m], low[m + 1]))  # at least m elements
    for m in range(1, n + 1):
        for s in range(1, 7):
            assert low[m][s - 1] == theorem(n, m, s), (n, m, s); count += 1; wrong += s > 1 and theorem(n, m, s) != conjecture(n, m, s)
print(f"n <= 30, s <= 6: all symmetric sets, {count} values agree with the theorem, the conjecture is wrong in {wrong} of them with s >= 2")
first = []
for n in range(1, 201):
    for m in range(1, n + 1):
        for s in range(1, 9):
            M = conjecture(n, m, s); O = smallest_odd(n, m, s); assert M == min(O, s * m + 1) and M - theorem(n, m, s) == (n % 2 == 0 and O > s * m)
            if s > 1 and M != theorem(n, m, s): first.append((n, m, s))
assert first[0] == (22, 4, 2); print("n <= 200, s <= 8: the formula for M is correct; first cases with s >= 2 where the conjecture fails:", *first[:6])
for s in range(1, 9):
    for p in (q for q in range(4 * s + 1, 120) if all(q % t for t in range(2, q))): assert sums((0, 1, p, 2 * p - 1), 2 * p, s)[s - 1] == 4 * s == conjecture(2 * p, 4, s) - 1
print("SIGNED SUMS PASSED")
