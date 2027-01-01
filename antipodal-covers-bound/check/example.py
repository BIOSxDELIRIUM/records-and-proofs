"""The identities of Section 3 on the (17,5,3)-cover. Standard library only.

The cover comes from the symplectic generalized quadrangle of order (4,4): its points are the 85 points of PG(3,4), its lines the 85 totally isotropic lines.
A spread of 17 lines gives the fibres. Two points are adjacent in the cover if they lie on a common line that is not in the spread. Here k = 16, p = m = 4.
"""
from itertools import combinations, product
MUL = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]                 # the field with 4 elements, addition is XOR
points = [p for p in product(range(4), repeat=4) if any(p) and next(x for x in p if x) == 1]; number = {p: i for i, p in enumerate(points)}; assert len(points) == 85
def norm(p): k = {1: 1, 2: 3, 3: 2}[next(x for x in p if x)]; return tuple(MUL[k][x] for x in p)
def form(p, q): return MUL[p[0]][q[1]] ^ MUL[p[1]][q[0]] ^ MUL[p[2]][q[3]] ^ MUL[p[3]][q[2]]
def join(p, q): return frozenset([number[q]] + [number[norm(tuple(x ^ MUL[k][y] for x, y in zip(p, q)))] for k in range(4)])
lines = sorted({join(p, q) for p, q in combinations(points, 2) if form(p, q) == 0}, key=sorted); assert len(lines) == 85 and all(len(l) == 5 for l in lines)
def spread(used, chosen):
    if len(used) == 85: return chosen
    p = min(set(range(85)) - used)
    for l in lines:
        if p in l and not l & used:
            s = spread(used | l, chosen + [l])
            if s: return s
fibres = spread(frozenset(), []); assert len(fibres) == 17; rest = [l for l in lines if l not in fibres]; assert len(rest) == 68
adj = [set() for _ in points]
for l in rest:
    for x in l: adj[x] |= l - {x}
fibre = {x: i for i, f in enumerate(fibres) for x in f}
for x in range(85):
    assert len(adj[x]) == 16 and sorted(fibre[y] for y in adj[x]) == [i for i in range(17) if i != fibre[x]] and sum(x in l for l in rest) == 4
    for y in range(x): assert len(adj[x] & adj[y]) == (3 if y in adj[x] else 0 if fibre[x] == fibre[y] else 3)
def rank(M, p=1000003):
    M = [[x % p for x in row] for row in M]; k = 0
    for c in range(len(M[0])):
        i = next((i for i in range(k, len(M)) if M[i][c]), None)
        if i is None: continue
        M[k], M[i] = M[i], M[k]; t = pow(M[k][c], -1, p); M[k] = [x * t % p for x in M[k]]
        for j in range(k + 1, len(M)):
            if M[j][c]: f = M[j][c]; M[j] = [(x - f * y) % p for x, y in zip(M[j], M[k])]
        k += 1
    return k
N = [[int(x in l) for l in rest] for x in range(85)]; g = 17 * 4 * 4 // 8
assert all(sum(a * b for a, b in zip(N[x], N[y])) == (4 if x == y else int(y in adj[x])) for x in range(85) for y in range(85)) and rank(N) == 85 - g == 51
print("the (17,5,3)-cover has 85 vertices and 68 lines with 5 vertices, N N^T = A + 4I, and rank N = 85 - 34 = 51 (at most 51 by this identity, at least 51 modulo a prime)"); print("EXAMPLE PASSED")
