"""Parity of Latin squares: (row parity)(column parity)(symbol parity) = (-1)^(n(n-1)/2).
Checked on random Latin squares of orders 2..9. They are built row by row: every row is a random perfect matching between
columns and the symbols that are still allowed there."""
import random, sys

def sign(p):
    s, seen = 0, [False] * len(p)
    for i in range(len(p)):
        c = 0
        while not seen[i]:
            seen[i] = True; i = p[i]; c += 1
        if c: s ^= (c - 1) & 1
    return s

def random_latin(n, rng):
    """Random completion row by row through bipartite matching with random order."""
    L = []
    for r in range(n):
        free = [[s for s in range(n) if all(L[q][c] != s for q in range(r))] for c in range(n)]
        for f in free: rng.shuffle(f)
        match = [-1] * n
        def go(c, seen):
            for s in free[c]:
                if s in seen: continue
                seen.add(s)
                if match[s] < 0 or go(match[s], seen):
                    match[s] = c; return True
            return False
        order = list(range(n)); rng.shuffle(order)
        for c in order: assert go(c, set())
        row = [0] * n
        for s in range(n): row[match[s]] = s
        L.append(row)
    return L

rng, bad = random.Random(5), 0
for n in range(2, 10):
    for _ in range(300):
        L = random_latin(n, rng)
        r = sum(sign(L[i]) for i in range(n))
        c = sum(sign([L[i][j] for i in range(n)]) for j in range(n))
        s = 0
        for v in range(n): s += sign([L[i].index(v) for i in range(n)])
        bad += (r + c + s - n * (n - 1) // 2) % 2
print("Latin parity identity, orders 2..9, 300 squares each, violations:", bad); sys.exit(bad > 0)
