"""Parity identity for the matchings of a Moore graph of odd degree k = n + 1, tested on the Petersen and Hoffman-Singleton graphs.

For non-adjacent x, y with common neighbour m, adjacency is a bijection N(x)-m -> N(y)-m. Fix an order on every N(x), give N(x)-m the
order in which m is moved to the front and removed (so the sign picks up the position of m), and let e(x,y) in F_2 be the parity.
M = (e(x,y)), Q = AM + MA restricted to edges, X = M + Q. Claim: X + AX + XA = C(n,2) (J + I + A) over F_2, also X1 = 0 and AXA = 0.
The row and column parities used in the proof are tested one by one."""
import itertools, random, sys
def petersen():
    V = list(itertools.combinations(range(5), 2)); return [[int(not set(a) & set(b)) for b in V] for a in V]
def hoffman_singleton():
    A = [[0] * 50 for _ in range(50)]
    def e(a, b): A[a][b] = A[b][a] = 1
    for h in range(5):
        for j in range(5):
            e(5 * h + j, 5 * h + (j + 1) % 5); e(25 + 5 * h + j, 25 + 5 * h + (j + 2) % 5)
            for i in range(5): e(5 * h + j, 25 + 5 * i + (h * i + j) % 5)
    return A
def sign(p):
    s, seen = 0, [False] * len(p)
    for i in range(len(p)):
        c = 0
        while not seen[i]: seen[i] = True; i = p[i]; c += 1
        if c: s ^= (c - 1) & 1
    return s
def test(A, rng):
    v = len(A); N = [[y for y in range(v) if A[x][y]] for x in range(v)]; n = len(N[0]) - 1; R = range(v)
    for l in N: rng.shuffle(l)
    common = lambda x, y: next(z for z in N[x] if A[z][y])
    def without(x, m): return [z for z in N[x] if z != m], N[x].index(m) & 1        # remaining order, sign of moving m to the front
    M = [[0] * v for _ in R]
    for x in R:
        for y in range(x):
            if A[x][y]: continue
            m = common(x, y); (a, s), (b, u) = without(x, m), without(y, m)
            M[x][y] = M[y][x] = sign([next(j for j, q in enumerate(b) if A[p][q]) for p in a]) ^ s ^ u
    dot = lambda p, q: sum(s & u for s, u in zip(p, q)) & 1
    def mul(X, Y): C = list(zip(*Y)); return [[dot(r, c) for c in C] for r in X]
    AM = mul(A, M); P = [[AM[x][y] ^ AM[y][x] for y in R] for x in R]; X = [[M[x][y] ^ (P[x][y] & A[x][y]) for y in R] for x in R]
    AX = mul(A, X); c = n * (n - 1) // 2 & 1
    bad = sum(X[x][y] ^ AX[x][y] ^ AX[y][x] != c * (x != y and not A[x][y]) for x in R for y in R)
    bad += sum(sum(r) & 1 for r in X) + sum(map(sum, mul(AX, A)))
    for w in R:                                                                      # rows and columns of the Latin squares
        for x, y in itertools.permutations(N[w], 2):
            (Rw, r0), (Cl, c0), (S, s0) = without(x, w), without(y, w), without(w, x); (S2, s2) = without(w, y)
            sym = lambda i, j, same: same if A[i][j] else common(common(i, j), w)
            for i in Rw: bad += sign([S.index(sym(i, j, y)) for j in Cl]) ^ c0 ^ s0 != M[i][y] ^ M[i][w]
            for j in Cl: bad += sign([S2.index(sym(i, j, x)) for i in Rw]) ^ r0 ^ s2 != M[j][x] ^ M[j][w]
    return n, c, sum(map(sum, M)) // 2, bad
def main():
    tot = 0
    for name, A in (("Petersen", petersen()), ("Hoffman-Singleton", hoffman_singleton())):
        for seed in range(3):
            n, c, odd, bad = test(A, random.Random(seed)); tot += bad
            print(f"{name}: n = {n}, C(n,2) mod 2 = {c}, odd matchings {odd}, violations {bad}", flush=True)
    print("SIGN IDENTITY CHECK", "FAILED" if tot else "PASSED", "| degree 57: n = 56, C(56,2) = 1540 is even"); return tot > 0
if __name__ == "__main__": sys.exit(main())
