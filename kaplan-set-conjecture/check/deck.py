"""The table of Section 5: explicit sets for every n, and the upper bounds for 28 <= n <= 47 and 61 <= n <= 81.

The upper bounds for 48 <= n <= 60 are proved by check/deck.cpp, whose values are repeated here. First argument: output of check/all_subsets.cpp.
"""
import sys
f3 = [int(l.split()[1]) for l in open(sys.argv[1])]; table = {}
for line in open("data/maxima.txt"):
    n, lines, *points = line.split(); n, lines = int(n), int(lines); pts = [tuple(map(int, p)) for p in points]; S = set(pts)
    assert len(S) == n and all(len(p) == 4 and set(p) <= {0, 1, 2} for p in S)
    count = sum(tuple((-a - b) % 3 for a, b in zip(p, q)) in S for p in S for q in S if p != q); assert count == 6 * lines
    table[n] = lines
assert sorted(table) == list(range(82)) and [table[n] for n in range(28)] == f3
print("explicit sets: 82 sizes, all line counts correct, equal to the values in dimension 3 up to n = 27")
F = [n + 6 * x for n, x in enumerate(f3)]
for n in range(28, 48):
    best = 0
    for a in range(-(-n // 3), 28):
        for b in range(min(a, n - a) + 1):
            c = n - a - b
            if c > b or c < 0: continue
            Q = a * a + b * b + c * c - a * b - b * c - c * a; C2 = 3 * (a ** 3 + b ** 3 + c ** 3 + 6 * a * b * c) - n ** 3
            if Q: best = max(best, min(F[a] + F[b] + F[c] + 6 * b * c, (2 * Q * n ** 3 + (81 * n - n * n) * C2) // (162 * Q)))
    assert (best - n) // 6 == table[n], n
print("28 <= n <= 47: the level sizes of an optimal set allow no more lines")
for n in range(61, 82): m = 81 - n; assert table[n] == 1080 - 40 * m + m * (m - 1) // 2
print("61 <= n <= 81: the complement contains no line, by inclusion-exclusion more lines are impossible")
g = [3, 4, 5, 6, 7, 8, 9, 15, 21, 26, 29, 32, 36]
for m in range(21, 34): assert table[81 - m] == 1080 - 40 * m + m * (m - 1) // 2 - g[m - 21]
print("48 <= n <= 60: equal to the bounds proved by check/deck.cpp"); print("TABLE PASSED")
