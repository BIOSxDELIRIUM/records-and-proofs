"""The arithmetic in the proofs of Proposition 3 and Theorems 6 and 7, exact."""
from fractions import Fraction
from math import ceil

assert [b for b in range(1, 57) if 56 % b == 0 and (b - 1) % 5 == 0] == [1, 56]
print("Proposition 3: the divisors b of 56 with b - 1 divisible by 5 are 1 and 56")

t = 48; rank = ceil(Fraction((7 * t) ** 2, t * 49 + t * (t - 1))); m = t - rank
pairs = min(a * (a - 1) + (t - a) * (t - a - 1) for a in range(t + 1)); assert (t - 2) % 4 == 2
lower = t * (t - 1 - 7) ** 2 + 4 * pairs - m * (49 - 7) ** 2
s = 57 - t; leaves = 56 * s; k = s - 1; p = lambda y: y * y + 2 * y - 6
assert all(p(-1 - x) == x * x - 7 for x in range(-8, 8))
closed = {0: 1, 1: 0, 2: k, 3: 0, 4: k * k + k * (k - 1)}                 # closed walks in a k-regular graph without 3- and 4-cycles
trace = leaves * (closed[4] + 4 * closed[3] - 8 * closed[2] - 24 * closed[1] + 36 * closed[0])   # p(y)^2 = y^4 + 4y^3 - 8y^2 - 24y + 36
exact = trace - p(k) ** 2 - (s - 1) * p(-1) ** 2
assert (rank, m, pairs, lower, trace, exact) == (25, 23, 1104, 40644, 46368, 40500) and lower > exact
print(f"Theorem 6: multiplicity of 7 at most {m}, lower bound {lower}, exact value {exact}")

# (P + Q)^T (P + Q) summed over the 55 branches is 110 I + 2 (J - I), and 110 I - 2 (J - I) for P - Q; on sum zero 108 and 112
assert (110 - 2, 110 + 2) == (108, 112)
size = 56; M = [[(i == j) + ((i == 0) != (j == 0)) + 1 & 1 for j in range(size)] for i in range(size)]   # I + A + J modulo 2 on the star of 56 fixed vertices
rows = [sum(x << j for j, x in enumerate(r)) for r in M]; rk = 0
while rows:
    a = rows.pop()
    if a: rk += 1; low = a & -a; rows = [x ^ a if x & low else x for x in rows]
value = Fraction(7 * 56 - 112 + Fraction(3250, 65), 15); assert rk == 54 and value == 22
print(f"Theorem 7: an automorphism of order two would have trace {value} on the eigenspace of -8, but the rank modulo 2 is {rk}")
F = Fraction; big, diagonal = F(54, 54 - 4), F(4, 54) * F(54, 54 - 4); cross = 3 * diagonal / 2
same, hole = 2 * cross, 3 * cross                                        # distance from the nearest integer in Step 3
assert (big, diagonal, cross, same, hole) == (F(54, 50), F(4, 50), F(6, 50), F(12, 50), F(18, 50)) and same + 2 * hole < 1 and hole < F(1, 2)
assert F(54 * 27, 50) < 30 < 54 - 2 and 5 + 5 * 5 < 50
sizes = [q for q in range(2, 7) if 56 % q == 0]; assert sizes == [2, 4] and all(2 * q * q < 56 and q % 3 for q in sizes)
print("Theorem 7, 54 branches: the rounding errors are at most 12/50 and 18/50, components have 2 or 4 points")
print("ARITHMETIC PASSED")
