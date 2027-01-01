"""EvenQuads. All 65536 subsets of F_2^4 (Lemma 3 and Theorem 1 there), formula (5) against the conjectured table of Byrapuram et al. for up to 63 cards,
and the union of two best sets used at the end of the proof. Standard library only."""
from itertools import combinations
from math import comb
def q(n):
    if n < 3: return 0
    h = 2
    while 2 * h < n: h *= 2
    return comb(h, 3) // 4 + h // 2 * comb(n - h, 2) + q(n - h)
def quads(S):
    S = set(S); return sum(a ^ b ^ c in S for a, b, c in combinations(sorted(S), 3)) // 4
assert all(quads(range(n)) == q(n) for n in range(65)); print("formula (5) equals the number of quads in {0, ..., n-1} for n <= 64 (direct count)")
masks = [sum(1 << x for x in s) for s in combinations(range(16), 4) if s[0] ^ s[1] ^ s[2] ^ s[3] == 0]; assert len(masks) == 140
flats = [m for u in range(1, 16) for c in (0, 1) for m in [sum(1 << x for x in range(16) if bin(x & u).count("1") % 2 == c)]]; assert len(flats) == 30
best, span = [0] * 17, [-1] * 17
for S in range(1 << 16):
    n = bin(S).count("1"); k = sum(m & S == m for m in masks); best[n] = max(best[n], k)
    if n <= 8 and k > span[n] and not any(S & ~f == 0 for f in flats): span[n] = k
assert best == [q(n) for n in range(17)]; print("all subsets of F_2^4: the largest numbers of quads are", *best)
assert q(3) == 0 and all(sum(m & sum(1 << x for x in s) == m for m in masks) == 0 for s in combinations(range(16), 4) if s[0] ^ s[1] ^ s[2] ^ s[3]); print("4 cards that do not lie in a plane: no quad, q(3) = 0")
for n in range(5, 9):
    assert span[n] <= q(n - 1) and (n == 5 or span[n] == q(n - 1)); print(f"{n} cards that do not lie in a three-dimensional subspace: at most {span[n]} quads, q({n - 1}) = {q(n - 1)}")
def orbit(S):
    """all images of a set under affine bijections of F_2^4 (as bit masks)"""
    moves = [lambda x, v=1 << i: x ^ v for i in range(4)] + [lambda x, i=i, j=j: x ^ ((x >> j & 1) << i) for i in range(4) for j in range(4) if i != j]
    tables = [[f(x) for x in range(16)] for f in moves]; seen = {S}; todo = [S]
    while todo:
        A = todo.pop()
        for T in tables:
            B = sum(1 << T[x] for x in range(16) if A >> x & 1)
            if B not in seen: seen.add(B); todo.append(B)
    return seen
number = [0] * 17
for S in range(1 << 16):
    n = bin(S).count("1"); number[n] += sum(m & S == m for m in masks) == q(n)
images = [len(orbit((1 << n) - 1)) for n in range(17)]
assert number == images; print("best sets of n points in F_2^4:", *number, "= number of images of {0, ..., n-1}")
for s in range(1, 33):
    for b in range(1, 33 - s): assert q(s + b - 1) >= q(s) + q(b)
TABLE = [0, 0, 0, 0, 1, 1, 3, 7, 14, 14, 18, 26, 39, 55, 77, 105, 140, 140, 148, 164, 189, 221, 263, 315, 378, 442, 518, 606, 707, 819, 945, 1085, 1240, 1240, 1256, 1288, 1337, 1401, 1483, 1583, 1702, 1830, 1978, 2146, 2335, 2543, 2773, 3025, 3300, 3556, 3836, 4140, 4469, 4821, 5199, 5603, 6034, 6482, 6958, 7462, 7995, 8555, 9145, 9765]
assert TABLE == [q(n) for n in range(len(TABLE))]; print(f"the conjectured table of Byrapuram et al. (0 to {len(TABLE) - 1} cards) is correct"); print("QUADS PASSED")
